// MiniCraft PSP - mundo de bloques 3D estilo Minecraft (modo creativo)
#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspctrl.h>
#include <pspgu.h>
#include <pspgum.h>
#include <psputils.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

PSP_MODULE_INFO("MiniCraft", PSP_MODULE_USER, 1, 0);
PSP_MAIN_THREAD_ATTR(PSP_THREAD_ATTR_USER | PSP_THREAD_ATTR_VFPU);

#define BUF_W 512
#define SCR_W 480
#define SCR_H 272
#define WX 128
#define WY 48
#define WZ 128
#define CS 16
#define CX (WX / CS)
#define CZ (WZ / CS)
#define WATER_LEVEL 14
#define NHOT 10
#define NOLD (6 + NHOT + 1 + 32)
#define BAGN 30
#define NMID (NOLD + BAGN)
#define NV3 (NMID + 24)
#define NV4 (NV3 + 6)
#define NV5 (NV4 + 8)
#define NSAVE (NV5 + 40)
#define INVC 8
#define INVR 3
#define EYE 1.62f
#define SKY 0xFFEBC987u

enum { AIR, GRASS, DIRT, STONE, SAND, LOG, LEAVES, PLANKS, BRICK, WATER, SNOW, COBBLE, GLASS, COAL, GRAVEL, BEDROCK, WOOLW, WOOLR, WOOLB, WOOLY, SHELF, TALLGRASS, FLOWR, FLOWY, IRONORE, GOLDORE, DIAORE, TABLE, SANDSTONE, SBRICK, FURNACE, BED, WHEAT0, WHEAT1, CACTUS, CHEST, NBLK };
static int store[40];
// objetos que no son bloques; las herramientas van de 4 en 4 (madera, piedra, hierro, diamante)
enum { STICK, COALI, IRON, GOLD, DIAMOND, MEAT, PICK, AXE = PICK + 4, SHOVEL = AXE + 4, SWORD = SHOVEL + 4, SEEDS = SWORD + 4, WHEAT, BREAD, NITEM };
#define NITEM0 (SWORD + 4)
static float bed[3];
static int item[NITEM], food = 10;
#define isplant(b) (((b) >= TALLGRASS && (b) <= FLOWY) || (b) == WHEAT0 || (b) == WHEAT1)

static unsigned char world[WX][WY][WZ];
static int hot[NHOT] = {GRASS, DIRT, STONE, COBBLE, SAND, LOG, LEAVES, PLANKS, BRICK, GLASS};
static const int invitems[30] = {
    GRASS, DIRT, STONE, COBBLE, SAND, GRAVEL, SNOW, COAL,
    LOG, LEAVES, PLANKS, BRICK, GLASS, SHELF, BED, WATER,
    WOOLW, WOOLR, WOOLB, WOOLY, TALLGRASS, FLOWR, FLOWY, IRONORE, GOLDORE, DIAORE, TABLE, SANDSTONE, SBRICK, FURNACE};
static const float RD[3] = {32.0f, 48.0f, 68.0f};
static int invopen = 0, icx = 0, icy = 0, rdist = 0;
static float taptimer = 0.0f;
static int menu = 1, msel = 0, survival = 0, hp = 10;
static int have[40], bag[BAGN];
static int recsel = 0;
static int pausa = 0, psel = 0, page = 0, held = 0;
// ajustes: distancia, camara, niebla, nubes, particulas, zombis, siempre de dia
#define NOPT 7
static int opt[NOPT] = {0, 1, 1, 1, 1, 1, 0};
static float air = 10.0f, mining = 0.0f, hurt = 0.0f;

typedef struct { float u, v; unsigned int c; float x, y, z; } Vtx;
typedef struct { unsigned int c; float x, y, z; } CVtx;
typedef struct { unsigned int c; short x, y, z; } V2;
typedef struct { Vtx *v; int n; int nop; int dirty; } Chunk;
static Chunk chunks[CX][CZ];

static unsigned int __attribute__((aligned(16))) list[262144];
static char savepath[300] = "world.sav";
static unsigned int seed = 1337;
static unsigned int __attribute__((aligned(16))) atlas[128 * 128];
static float tod = 0.8f, cloudt = 0.0f;

// ---------- utilidades ----------
static float hashf(int x, int z) {
    unsigned int h = (unsigned int)x * 374761393u + (unsigned int)z * 668265263u + seed;
    h = (h ^ (h >> 13)) * 1274126177u;
    h ^= h >> 16;
    return (h & 0xFFFF) / 65535.0f;
}
static float vnoise(float x, float z) {
    int xi = (int)floorf(x), zi = (int)floorf(z);
    float fx = x - xi, fz = z - zi;
    fx = fx * fx * (3 - 2 * fx);
    fz = fz * fz * (3 - 2 * fz);
    float a = hashf(xi, zi), b = hashf(xi + 1, zi), c = hashf(xi, zi + 1), d = hashf(xi + 1, zi + 1);
    return a + (b - a) * fx + (c - a) * fz + (a - b - c + d) * fx * fz;
}
static unsigned int pack(float r, float g, float b) {
    if (r > 255) r = 255;
    if (g > 255) g = 255;
    if (b > 255) b = 255;
    return 0xFF000000u | ((unsigned int)b << 16) | ((unsigned int)g << 8) | (unsigned int)r;
}

static int blk(int x, int y, int z) {
    if (y < 0) return STONE;
    if (y >= WY) return AIR;
    if (x < 0 || x >= WX || z < 0 || z >= WZ) return STONE;
    return world[x][y][z];
}
static int solid(int b) { return b != AIR && b != WATER && !isplant(b); }
static int inworld(int x, int y, int z) { return x >= 0 && x < WX && y >= 0 && y < WY && z >= 0 && z < WZ; }

// ---------- mundo ----------
static float h2(int a, int b, int c) {
    unsigned int h = (unsigned int)a * 73856093u ^ (unsigned int)b * 19349663u ^ (unsigned int)c * 83492791u;
    h = (h ^ (h >> 13)) * 1274126177u;
    h ^= h >> 16;
    return (h & 255) / 255.0f;
}

static void gen_world(void) {
    int x, y, z, i;
    memset(world, 0, sizeof(world));
    for (x = 0; x < WX; x++)
        for (z = 0; z < WZ; z++) {
            int hh = (int)(6 + vnoise(x * 0.02f, z * 0.02f) * 24 + vnoise(x * 0.06f, z * 0.06f) * 8 + vnoise(x * 0.15f, z * 0.15f) * 3);
            if (hh > WY - 8) hh = WY - 8;
            for (y = 0; y <= hh; y++) {
                int b;
                if (y < hh - 3) {
                    float o = h2(x, y, z);
                    b = (y < hh - 4 && o > 0.975f) ? COAL : STONE;
                    if (o < 0.016f) b = IRONORE;
                    if (y < 14 && o > 0.45f && o < 0.458f) b = GOLDORE;
                    if (y < 10 && o > 0.6f && o < 0.608f) b = DIAORE;
                }
                else if (y < hh) b = (hh >= 31) ? STONE : DIRT;
                else if (hh <= WATER_LEVEL + 1) b = (hh <= WATER_LEVEL - 1 && vnoise(x * 0.12f, z * 0.12f) > 0.55f) ? GRAVEL : SAND;
                else if (hh >= 36) b = SNOW;
                else if (hh >= 31) b = STONE;
                else b = GRASS;
                {
                    float bio = vnoise(x * 0.018f + 40.0f, z * 0.018f + 40.0f);
                    if (bio > 0.63f && y >= hh - 3 && hh < 31 && b != GRAVEL) b = SAND;
                    else if (bio < 0.34f && b == GRASS) b = SNOW;
                }
                if (y == 0) b = BEDROCK;
                world[x][y][z] = b;
            }
            for (y = hh + 1; y <= WATER_LEVEL; y++) world[x][y][z] = WATER;
        }
    for (i = 0; i < 45; i++) {                      // cuevas: tuneles que serpentean
        float cx = (float)(rand() % WX), cz = (float)(rand() % WZ), cy = 5.0f + rand() % 18;
        float a = (rand() % 628) / 100.0f, up = 0.0f;
        int step, dx, dy, dz;
        for (step = 0; step < 70; step++) {
            a += (rand() % 100 - 50) / 130.0f;
            up = up * 0.8f + (rand() % 100 - 50) / 250.0f;
            cx += cosf(a); cz += sinf(a); cy += up;
            if (cy < 3) cy = 3;
            for (dx = -1; dx <= 1; dx++)
                for (dy = -1; dy <= 1; dy++)
                    for (dz = -1; dz <= 1; dz++) {
                        int bx = (int)cx + dx, by = (int)cy + dy, bz = (int)cz + dz;
                        if (abs(dx) + abs(dy) + abs(dz) > 2 || bx < 1 || bx >= WX - 1 || by < 1 || by >= WY - 1 || bz < 1 || bz >= WZ - 1) continue;
                        if (world[bx][by][bz] == WATER || world[bx][by + 1][bz] == WATER || world[bx - 1][by][bz] == WATER ||
                            world[bx + 1][by][bz] == WATER || world[bx][by][bz - 1] == WATER || world[bx][by][bz + 1] == WATER) continue;
                        world[bx][by][bz] = AIR;
                    }
        }
    }
    for (i = 0; i < 540; i++) {
        x = 3 + rand() % (WX - 6);
        z = 3 + rand() % (WZ - 6);
        for (y = WY - 1; y > 0 && world[x][y][z] == AIR; y--) {}
        if (world[x][y][z] != GRASS) continue;
        int h = 4 + rand() % 2, dy, dx, dz;
        for (dy = 1; dy <= h; dy++) world[x][y + dy][z] = LOG;
        for (dy = h - 2; dy <= h + 1; dy++) {
            int r = (dy <= h - 1) ? 2 : 1;
            for (dx = -r; dx <= r; dx++)
                for (dz = -r; dz <= r; dz++) {
                    if (r == 2 && abs(dx) == 2 && abs(dz) == 2 && (rand() & 1)) continue;
                    int yy = y + dy;
                    if (yy < WY && world[x + dx][yy][z + dz] == AIR) world[x + dx][yy][z + dz] = LEAVES;
                }
        }
    }
    for (i = 0; i < 500; i++) {                 // cactus en el desierto
        x = 1 + rand() % (WX - 2);
        z = 1 + rand() % (WZ - 2);
        for (y = WY - 4; y > 0 && world[x][y][z] == AIR; y--) {}
        if (world[x][y][z] != SAND || y <= WATER_LEVEL + 1) continue;
        world[x][y + 1][z] = CACTUS;
        if (i & 1) world[x][y + 2][z] = CACTUS;
    }
    for (x = 0; x < WX; x++)
        for (z = 0; z < WZ; z++) {
            for (y = WY - 2; y > 0 && world[x][y][z] == AIR; y--) {}
            if (world[x][y][z] != GRASS) continue;
            float rr = h2(x, 77, z);
            if (rr > 0.84f) world[x][y + 1][z] = TALLGRASS;
            else if (rr < 0.012f) world[x][y + 1][z] = FLOWR;
            else if (rr < 0.024f) world[x][y + 1][z] = FLOWY;
        }
}

// ---------- texturas (se generan por codigo) ----------
static unsigned int packa(float r, float g, float b, int a) {
    if (r > 255) r = 255;
    if (g > 255) g = 255;
    if (b > 255) b = 255;
    return ((unsigned int)a << 24) | ((unsigned int)b << 16) | ((unsigned int)g << 8) | (unsigned int)r;
}

static void gen_atlas(void) {
    int t, x, y;
    for (t = 0; t < 40; t++)
        for (y = 0; y < 16; y++)
            for (x = 0; x < 16; x++) {
                float n = h2(t, x, y), m = h2(t + 50, x / 2, y / 2);
                float r = 125, g = 125, b = 125, k = 0.82f + 0.3f * n;
                int a = 255;
                switch (t) {
                case 0: r = 88; g = 165; b = 52; k = 0.8f + 0.4f * n; break;
                case 1:
                    if (y < 3 + (h2(1, x, 0) > 0.5f ? 1 : 0)) { r = 88; g = 165; b = 52; }
                    else { r = 134; g = 96; b = 67; }
                    k = 0.8f + 0.4f * n; break;
                case 2: r = 134; g = 96; b = 67; k = (n > 0.93f) ? 0.6f : 0.78f + 0.44f * n; break;
                case 3: if (m > 0.8f) k *= 0.85f; break;
                case 4: r = 219; g = 207; b = 142; k = 0.93f + 0.14f * n; break;
                case 5: r = 102; g = 78; b = 48; k = 0.7f + 0.3f * h2(5, x, 0) + 0.15f * n; break;
                case 6: {
                    float dx = fabsf((float)(x * 2 - 15)) / 2.0f, dy = fabsf((float)(y * 2 - 15)) / 2.0f;
                    float d = dx > dy ? dx : dy;
                    if (d > 6.5f) { r = 102; g = 78; b = 48; k = 0.8f + 0.2f * n; }
                    else { r = 176; g = 140; b = 88; k = (((int)d) % 2 ? 0.85f : 1.0f) * (0.95f + 0.1f * n); }
                    break; }
                case 7: r = 45; g = 125; b = 35; k = 0.55f + 0.8f * n; if (m > 0.75f) k *= 0.7f; break;
                case 8:
                    r = 170; g = 130; b = 80; k = 0.9f + 0.2f * n;
                    if (y % 4 == 3) k *= 0.7f;
                    if (x == (((y / 4) % 2) ? 4 : 11)) k *= 0.75f;
                    break;
                case 9:
                    if (y % 4 == 3 || (x + ((y / 4) % 2) * 4) % 8 == 7) { r = 175; g = 170; b = 165; k = 0.9f + 0.1f * n; }
                    else { r = 150; g = 60; b = 50; k = 0.85f + 0.3f * n; }
                    break;
                case 10: r = 40; g = 100; b = 215; k = 0.9f + 0.2f * h2(10, x / 3, y / 3); break;
                case 11: r = 240; g = 245; b = 250; k = 0.93f + 0.07f * n; break;
                case 12:
                    if (y < 4 + (h2(12, x, 0) > 0.5f ? 1 : 0)) { r = 240; g = 245; b = 250; }
                    else { r = 134; g = 96; b = 67; }
                    k = 0.85f + 0.2f * n; break;
                case 13: {
                    int xx = x + ((y / 4) % 2) * 2;
                    k = (0.65f + 0.35f * h2(13, xx / 4, y / 4)) * (0.95f + 0.1f * n);
                    if (y % 4 == 0 || xx % 4 == 0) k *= 0.62f;
                    break; }
                case 14:
                    if (x == 0 || y == 0 || x == 15 || y == 15) { r = 190; g = 225; b = 235; }
                    else if ((x - y == 0 || x - y == 1) && x >= 3 && x <= 7) { r = 230; g = 245; b = 250; }
                    else a = 0;
                    k = 1.0f; break;
                case 15:
                    if (h2(15, x / 3, y / 3) > 0.7f && n > 0.25f) { r = 35; g = 35; b = 35; k = 0.8f + 0.4f * n; }
                    break;
                case 16:
                    k = 0.6f + 0.6f * n;
                    if (m > 0.7f) { r = 150; g = 148; b = 145; } else if (m < 0.25f) { r = 100; g = 98; b = 96; }
                    break;
                case 17: r = 60; g = 60; b = 60; k = 0.5f + 0.9f * n; if (m > 0.7f) k *= 0.6f; break;
                case 18: case 19: case 20: case 21: {
                    static const unsigned char cw[4][3] = {{235, 235, 235}, {175, 45, 45}, {55, 70, 190}, {235, 200, 50}};
                    r = cw[t - 18][0]; g = cw[t - 18][1]; b = cw[t - 18][2];
                    k = 0.92f + 0.14f * n;
                    break; }
                case 22:
                    if (y < 2 || y > 13 || y == 7 || y == 8) { r = 170; g = 130; b = 80; k = 0.9f + 0.2f * n; }
                    else {
                        static const unsigned char bk[4][3] = {{160, 50, 45}, {60, 80, 160}, {60, 130, 60}, {200, 170, 60}};
                        int bi = (int)(h2(22, x / 3, y / 8) * 4.0f) & 3;
                        r = bk[bi][0]; g = bk[bi][1]; b = bk[bi][2];
                        k = (x % 3 == 2) ? 0.5f : 0.85f + 0.3f * n;
                    }
                    break;
                case 23: {
                    int hgt = (h2(23, x, 0) > 0.3f) ? 4 + (int)(h2(23, x, 1) * 10.0f) : 0;
                    if (y >= 16 - hgt) { r = 70; g = 150; b = 50; k = 0.7f + 0.5f * n; } else a = 0;
                    break; }
                case 24: case 25: {
                    float fdx = x - 7.5f, fdy = y - 4.0f;
                    a = 0;
                    if ((x == 7 || x == 8) && y >= 6) { r = 50; g = 140; b = 40; a = 255; }
                    else if (y >= 9 && y <= 11 && ((x >= 4 && x <= 6) || (x >= 9 && x <= 11))) { r = 50; g = 140; b = 40; a = 255; }
                    if (fdx * fdx + fdy * fdy <= 10.0f) {
                        a = 255;
                        if (x >= 7 && x <= 8 && y >= 3 && y <= 4) { r = 240; g = 200; b = 60; }
                        else if (t == 24) { r = 205; g = 40; b = 40; }
                        else { r = 245; g = 215; b = 50; }
                    }
                    k = 0.9f + 0.2f * n;
                    break; }
                case 26: case 27: case 28:
                    if (h2(t, x / 3, y / 3) > 0.62f && n > 0.2f) {
                        if (t == 26) { r = 215; g = 170; b = 140; } else if (t == 27) { r = 250; g = 215; b = 60; } else { r = 80; g = 225; b = 230; }
                    }
                    break;
                case 29: case 30:
                    r = 170; g = 120; b = 70; k = 0.85f + 0.25f * n;
                    if (t == 29 && (x % 5 == 0 || y % 5 == 0)) k *= 0.6f;
                    if (t == 30 && (y < 3 || (x > 2 && x < 7 && y > 5 && y < 12))) k *= 0.6f;
                    break;
                case 31: r = 216; g = 202; b = 145; k = (y % 8 == 0) ? 0.75f : 0.92f + 0.1f * n; break;
                case 32: if (y % 8 == 0 || (x + (y / 8) * 8) % 16 == 0) k *= 0.55f; break;
                case 33:
                    if (x > 3 && x < 12 && y > 8 && y < 14) k = 0.25f;
                    else if (y == 4 || y == 0) k *= 0.6f;
                    break;
                case 34: r = 175; g = 40; b = 40; if (y < 5) { r = 235; g = 235; b = 235; } break;
                case 35: r = 170; g = 130; b = 80; if (y < 8) { r = 175; g = 40; b = 40; } break;
                case 36: case 37:
                    a = 0;
                    if ((x % 3 == 1) && y >= (t == 36 ? 10 : 3)) {
                        a = 255; r = 80; g = 170; b = 50;
                        if (t == 37) { r = 215; g = 180; b = 60; }
                    }
                    break;
                case 38: r = 40; g = 135; b = 45; k = (x % 4 == 1) ? 0.65f : 0.9f + 0.2f * n; if (n > 0.92f) k = 1.7f; break;
                case 39:
                    r = 165; g = 110; b = 45;
                    if (x == 0 || x == 15 || y == 0 || y == 15 || y == 6) k *= 0.55f;
                    if (x > 5 && x < 10 && y > 4 && y < 9) { r = 200; g = 200; b = 190; }
                    break;
                }
                atlas[((t / 8) * 16 + y) * 128 + (t % 8) * 16 + x] = packa(r * k, g * k, b * k, a);
            }
}

static int tile_of(int b, int f) {
    switch (b) {
    case GRASS: return f == 2 ? 0 : (f == 3 ? 2 : 1);
    case DIRT: return 2;
    case STONE: return 3;
    case SAND: return 4;
    case LOG: return (f == 2 || f == 3) ? 6 : 5;
    case LEAVES: return 7;
    case PLANKS: return 8;
    case BRICK: return 9;
    case WATER: return 10;
    case SNOW: return f == 2 ? 11 : (f == 3 ? 2 : 12);
    case COBBLE: return 13;
    case GLASS: return 14;
    case COAL: return 15;
    case GRAVEL: return 16;
    case BEDROCK: return 17;
    case WOOLW: return 18;
    case WOOLR: return 19;
    case WOOLB: return 20;
    case WOOLY: return 21;
    case SHELF: return (f == 2 || f == 3) ? 8 : 22;
    case TALLGRASS: return 23;
    case FLOWR: return 24;
    case FLOWY: return 25;
    case IRONORE: return 26;
    case GOLDORE: return 27;
    case DIAORE: return 28;
    case TABLE: return f == 2 ? 29 : (f == 3 ? 8 : 30);
    case SANDSTONE: return 31;
    case SBRICK: return 32;
    case FURNACE: return (f == 2 || f == 3) ? 3 : 33;
    case BED: return f == 2 ? 34 : (f == 3 ? 8 : 35);
    case WHEAT0: return 36;
    case WHEAT1: return 37;
    case CACTUS: return 38;
    case CHEST: return (f == 2 || f == 3) ? 8 : 39;
    }
    return 3;
}
static void tile_uv(int t, float *u0, float *v0, float *u1, float *v1) {
    float tx = (float)((t % 8) * 16), ty = (float)((t / 8) * 16);
    *u0 = (tx + 0.02f) / 128.0f; *u1 = (tx + 15.98f) / 128.0f;
    *v0 = (ty + 0.02f) / 128.0f;  *v1 = (ty + 15.98f) / 128.0f;
}

// ---------- mallas ----------
static const int DX[6] = {1, -1, 0, 0, 0, 0}, DY[6] = {0, 0, 1, -1, 0, 0}, DZ[6] = {0, 0, 0, 0, 1, -1};
static const float SH[6] = {0.85f, 0.75f, 1.0f, 0.5f, 0.65f, 0.7f};
static const unsigned char FC[6][4][3] = {
    {{1, 0, 0}, {1, 1, 0}, {1, 1, 1}, {1, 0, 1}}, {{0, 0, 0}, {0, 0, 1}, {0, 1, 1}, {0, 1, 0}},
    {{0, 1, 0}, {0, 1, 1}, {1, 1, 1}, {1, 1, 0}}, {{0, 0, 0}, {1, 0, 0}, {1, 0, 1}, {0, 0, 1}},
    {{0, 0, 1}, {1, 0, 1}, {1, 1, 1}, {0, 1, 1}}, {{0, 0, 0}, {0, 1, 0}, {1, 1, 0}, {1, 0, 0}}};

static int face_visible(int b, int n) {
    if (b == WATER) return n == AIR;
    if (b == GLASS) return n == AIR || n == WATER || isplant(n);
    return n == AIR || n == WATER || n == GLASS || isplant(n);
}

// oclusion ambiental por vertice (sombras suaves en las esquinas)
static float vertex_ao(int x, int y, int z, int f, const unsigned char *p) {
    int ax = f >> 1, a1 = (ax + 1) % 3, a2 = (ax + 2) % 3;
    int bx = x + DX[f], by = y + DY[f], bz = z + DZ[f];
    int o1[3] = {0, 0, 0}, o2[3] = {0, 0, 0};
    o1[a1] = p[a1] ? 1 : -1;
    o2[a2] = p[a2] ? 1 : -1;
    int s1 = solid(blk(bx + o1[0], by + o1[1], bz + o1[2]));
    int s2 = solid(blk(bx + o2[0], by + o2[1], bz + o2[2]));
    int c = solid(blk(bx + o1[0] + o2[0], by + o1[1] + o2[1], bz + o1[2] + o2[2]));
    int ao = (s1 && s2) ? 0 : 3 - (s1 + s2 + c);
    static const float t[4] = {0.5f, 0.68f, 0.84f, 1.0f};
    return t[ao];
}

static void emit_plant(Vtx *o, int x, int y, int z, int tile) {
    float u0, v0, u1, v1;
    int q;
    unsigned int col = pack(235, 235, 235);
    tile_uv(tile, &u0, &v0, &u1, &v1);
    for (q = 0; q < 2; q++) {
        float x1 = q ? x + 1.0f : (float)x, z1 = (float)z, x2 = q ? (float)x : x + 1.0f, z2 = z + 1.0f;
        Vtx a = {u0, v1, col, x1, (float)y, z1}, b = {u1, v1, col, x2, (float)y, z2};
        Vtx c = {u1, v0, col, x2, y + 1.0f, z2}, d = {u0, v0, col, x1, y + 1.0f, z1};
        o[q * 6] = a; o[q * 6 + 1] = b; o[q * 6 + 2] = c;
        o[q * 6 + 3] = a; o[q * 6 + 4] = c; o[q * 6 + 5] = d;
        o[12 + q * 6] = a; o[12 + q * 6 + 1] = c; o[12 + q * 6 + 2] = b;
        o[12 + q * 6 + 3] = a; o[12 + q * 6 + 4] = d; o[12 + q * 6 + 5] = c;
    }
}

// los 6 vertices (2 triangulos) de una cara
static void make_face(Vtx *o, int x, int y, int z, int b, int f) {
    static const int ord[2][6] = {{0, 1, 2, 0, 2, 3}, {1, 2, 3, 1, 3, 0}};
    Vtx q[4];
    float ao[4], u0, v0, u1, v1;
    int k, d;
    tile_uv(tile_of(b, f), &u0, &v0, &u1, &v1);
    for (k = 0; k < 4; k++) {
        const unsigned char *p = FC[f][k];
        int pu, pv;
        ao[k] = (b == WATER) ? 1.0f : vertex_ao(x, y, z, f, p);
        float sh = SH[f] * ao[k];
        unsigned int col = pack(255 * sh, 255 * sh, 255 * sh);
        if (b == WATER) col = (col & 0x00FFFFFFu) | (165u << 24);
        if (f == 2 || f == 3) { pu = p[0]; pv = p[2]; }
        else { pu = (f < 2) ? p[2] : p[0]; pv = 1 - p[1]; }
        q[k].u = pu ? u1 : u0;
        q[k].v = pv ? v1 : v0;
        q[k].c = col;
        q[k].x = (float)(x + p[0]);
        q[k].y = (float)y + ((b == WATER && p[1]) ? 0.88f : (float)p[1]);
        q[k].z = (float)(z + p[2]);
    }
    d = (ao[0] + ao[2] >= ao[1] + ao[3]) ? 0 : 1;
    for (k = 0; k < 6; k++) o[k] = q[ord[d][k]];
}

// La PSP descarta triangulos grandes muy cerca de la camara: las caras
// cercanas se vuelven a dibujar partidas en triangulos pequenos.
#define NSUB 3
#define NEARMAX 7200
static Vtx mix3(const Vtx *a, const Vtx *b, const Vtx *c, int i, int j) {
    float wb = (float)i / NSUB, wc = (float)j / NSUB, wa = 1.0f - wb - wc;
    Vtx r;
    unsigned int col = 0;
    int s;
    r.u = a->u * wa + b->u * wb + c->u * wc;
    r.v = a->v * wa + b->v * wb + c->v * wc;
    r.x = a->x * wa + b->x * wb + c->x * wc;
    r.y = a->y * wa + b->y * wb + c->y * wc;
    r.z = a->z * wa + b->z * wb + c->z * wc;
    for (s = 0; s < 32; s += 8) {
        float v = ((a->c >> s) & 255) * wa + ((b->c >> s) & 255) * wb + ((c->c >> s) & 255) * wc;
        col |= (unsigned int)(v + 0.5f) << s;
    }
    r.c = col;
    return r;
}
static int subdivide(Vtx *o, const Vtx *t) {
    int i, j, n = 0;
    for (i = 0; i < NSUB; i++)
        for (j = 0; j < NSUB - i; j++) {
            o[n++] = mix3(t, t + 1, t + 2, i, j);
            o[n++] = mix3(t, t + 1, t + 2, i + 1, j);
            o[n++] = mix3(t, t + 1, t + 2, i, j + 1);
            if (i + j < NSUB - 1) {
                o[n++] = mix3(t, t + 1, t + 2, i + 1, j);
                o[n++] = mix3(t, t + 1, t + 2, i + 1, j + 1);
                o[n++] = mix3(t, t + 1, t + 2, i, j + 1);
            }
        }
    return n;
}
static void draw_near(float ex, float ey, float ez) {
    Vtx *o = (Vtx *)sceGuGetMemory(NEARMAX * sizeof(Vtx));
    int bx = (int)floorf(ex), by = (int)floorf(ey), bz = (int)floorf(ez), x, y, z, f, n = 0;
    for (x = bx - 1; x <= bx + 1; x++)
        for (y = by - 2; y <= by + 1; y++)
            for (z = bz - 1; z <= bz + 1; z++) {
                if (!inworld(x, y, z) || !solid(world[x][y][z])) continue;
                int b = world[x][y][z];
                for (f = 0; f < 6; f++) {
                    Vtx q[6];
                    // solo caras visibles que miran hacia el ojo
                    if ((ex - x - 0.5f) * DX[f] + (ey - y - 0.5f) * DY[f] + (ez - z - 0.5f) * DZ[f] <= 0.5f) continue;
                    if (!face_visible(b, blk(x + DX[f], y + DY[f], z + DZ[f]))) continue;
                    if (n + 2 * 3 * NSUB * NSUB > NEARMAX) continue;
                    make_face(q, x, y, z, b, f);
                    n += subdivide(o + n, q);
                    n += subdivide(o + n, q + 3);
                }
            }
    if (n) sceGumDrawArray(GU_TRIANGLES, GU_TEXTURE_32BITF | GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, n, 0, o);
}

// ---------- particulas al romper ----------
#define NPART 48
static struct { float x, y, z, vx, vy, vz, life; unsigned int c; } part[NPART];
static void burst(int x, int y, int z, int b) {
    static int next = 0;
    int i, t = tile_of(b, 4);
    for (i = 0; i < 16; i++) {
        int k = next, tx = rand() % 16, ty = rand() % 16;
        unsigned int c = atlas[((t / 8) * 16 + ty) * 128 + (t % 8) * 16 + tx];
        next = (next + 1) % NPART;
        if (!(c >> 24)) c = atlas[((t / 8) * 16 + 8) * 128 + (t % 8) * 16 + 7];
        part[k].c = c | 0xFF000000u;
        part[k].x = x + (rand() % 100) / 100.0f;
        part[k].y = y + (rand() % 100) / 100.0f;
        part[k].z = z + (rand() % 100) / 100.0f;
        part[k].vx = (rand() % 100 - 50) / 25.0f;
        part[k].vy = (rand() % 100) / 25.0f;
        part[k].vz = (rand() % 100 - 50) / 25.0f;
        part[k].life = 0.5f;
    }
}

static void build_chunk(int cx, int cz) {
    Chunk *c = &chunks[cx][cz];
    int x0 = cx * CS, z0 = cz * CS, pass, phase, x, y, z, f, n = 0;
    if (c->v) { free(c->v); c->v = 0; }
    c->n = 0;
    c->nop = 0;
    for (pass = 0; pass < 2; pass++) {
        n = 0;
        for (phase = 0; phase < 2; phase++) {          // fase 0 = opacos, fase 1 = agua
            for (x = x0; x < x0 + CS; x++)
                for (y = 0; y < WY; y++)
                    for (z = z0; z < z0 + CS; z++) {
                        int b = world[x][y][z];
                        if (!b || (b == WATER) != phase) continue;
                        if (isplant(b)) {
                            if (pass == 1) emit_plant(c->v + n, x, y, z, tile_of(b, 0));
                            n += 24;
                            continue;
                        }
                        for (f = 0; f < 6; f++) {
                            if (!face_visible(b, blk(x + DX[f], y + DY[f], z + DZ[f]))) continue;
                            if (pass == 1) {
                                Vtx q[6];
                                make_face(q, x, y, z, b, f);
                                memcpy(c->v + n, q, sizeof(q));
                            }
                            n += 6;
                        }
                    }
            if (pass == 1 && phase == 0) c->nop = n;
        }
        if (pass == 0) {
            if (n == 0) return;
            c->v = (Vtx *)malloc(n * sizeof(Vtx));
            if (!c->v) return;
        }
    }
    c->n = n;
}

static void mark(int x, int z) {
    int cx = x / CS, cz = z / CS;
    chunks[cx][cz].dirty = 1;
    if (x % CS == 0 && cx > 0) chunks[cx - 1][cz].dirty = 1;
    if (x % CS == CS - 1 && cx + 1 < CX) chunks[cx + 1][cz].dirty = 1;
    if (z % CS == 0 && cz > 0) chunks[cx][cz - 1].dirty = 1;
    if (z % CS == CS - 1 && cz + 1 < CZ) chunks[cx][cz + 1].dirty = 1;
}
#define NFLOW 256
static struct { short x, y, z, n; } flow[NFLOW];
static int nflow = 0;
static void push_flow(int x, int y, int z, int n) {
    if (n <= 0 || nflow >= NFLOW || x < 0 || x >= WX || y < 1 || y >= WY || z < 0 || z >= WZ) return;
    flow[nflow].x = x; flow[nflow].y = y; flow[nflow].z = z; flow[nflow].n = n; nflow++;
}
static void update_water(float dt) {
    static float timer = 0;
    int i, count = nflow;
    timer += dt;
    if (timer < 0.25f || !count) return;
    timer = 0;
    for (i = 0; i < count; i++) {
        int x = flow[i].x, y = flow[i].y, z = flow[i].z, n = flow[i].n, b = world[x][y][z];
        if (b != AIR && !isplant(b)) continue;
        if ((y + 1 < WY && world[x][y + 1][z] == WATER) || (x > 0 && world[x - 1][y][z] == WATER) ||
            (x + 1 < WX && world[x + 1][y][z] == WATER) || (z > 0 && world[x][y][z - 1] == WATER) ||
            (z + 1 < WZ && world[x][y][z + 1] == WATER)) {
            world[x][y][z] = WATER;
            mark(x, z);
            push_flow(x - 1, y, z, n - 1); push_flow(x + 1, y, z, n - 1);
            push_flow(x, y, z - 1, n - 1); push_flow(x, y, z + 1, n - 1);
            push_flow(x, y - 1, z, n);
        }
    }
    nflow -= count;
    memmove(flow, flow + count, nflow * sizeof(flow[0]));
}
static void set_block(int x, int y, int z, int b) {
    if (b == AIR) push_flow(x, y, z, 8);
    world[x][y][z] = b;
    if (b == AIR && y + 1 < WY && isplant(world[x][y + 1][z])) world[x][y + 1][z] = AIR;
    mark(x, z);
}

// ---------- jugador ----------
static float px, py, pz, vy, yaw, pitch;
static int onground, fly, sel;

static int collides(float x, float y, float z) {
    int x0 = (int)floorf(x - 0.3f), x1 = (int)floorf(x + 0.3f);
    int y0 = (int)floorf(y + 0.001f), y1 = (int)floorf(y + 1.79f);
    int z0 = (int)floorf(z - 0.3f), z1 = (int)floorf(z + 0.3f), a, b, c;
    for (a = x0; a <= x1; a++)
        for (b = y0; b <= y1; b++)
            for (c = z0; c <= z1; c++)
                if (solid(blk(a, b, c))) return 1;
    return 0;
}

static void spawn(void) {
    int x = WX / 2, z = WZ / 2, y, i;
    for (i = 0; i < 3000; i++) {
        int tx = WX / 2 + rand() % 41 - 20, tz = WZ / 2 + rand() % 41 - 20;
        for (y = WY - 1; y > 0 && world[tx][y][tz] == AIR; y--) {}
        if (world[tx][y][tz] == GRASS) { x = tx; z = tz; break; }
    }
    for (y = WY - 1; y > 0 && world[x][y][z] == AIR; y--) {}
    px = x + 0.5f; pz = z + 0.5f; py = (float)(y + 1);
    vy = 0; yaw = 0; pitch = 0; sel = 0; fly = 0;
}

static void save_game(void) {
    FILE *f = fopen(savepath, "wb");
    if (!f) return;
    float d[NSAVE] = {px, py, pz, yaw, pitch, (float)sel};
    int hi;
    for (hi = 0; hi < NHOT; hi++) d[6 + hi] = (float)hot[hi];
    d[6 + NHOT] = (float)hp;
    for (hi = 0; hi < 32; hi++) d[7 + NHOT + hi] = (float)have[hi];
    for (hi = 0; hi < BAGN; hi++) d[NOLD + hi] = (float)bag[hi];
    for (hi = 0; hi < NITEM0; hi++) d[NMID + hi] = (float)item[hi];
    for (hi = 0; hi < 3; hi++) { d[NV3 + hi] = (float)item[SEEDS + hi]; d[NV3 + 3 + hi] = bed[hi]; }
    d[NMID + 23] = (float)(food + 1);
    for (hi = 0; hi < 8; hi++) d[NV4 + hi] = (float)have[32 + hi];
    for (hi = 0; hi < 40; hi++) d[NV5 + hi] = (float)store[hi];
    fwrite(world, 1, sizeof(world), f);
    fwrite(d, sizeof(float), NSAVE, f);
    fclose(f);
}
static int load_game(void) {
    FILE *f = fopen(savepath, "rb");
    if (!f) return 0;
    float d[NSAVE] = {0};
    long sz, nd;
    int hi;
    fseek(f, 0, SEEK_END);
    sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    nd = (sz - (long)sizeof(world)) / (long)sizeof(float);
    if ((nd != NOLD && nd != NMID && nd != NV3 && nd != NV4 && nd != NV5 && nd != NSAVE) || sz != (long)(sizeof(world) + nd * sizeof(float))) { fclose(f); return 0; }
    int ok = fread(world, 1, sizeof(world), f) == sizeof(world) && fread(d, sizeof(float), nd, f) == (size_t)nd;
    fclose(f);
    if (!ok) return 0;
    px = d[0]; py = d[1]; pz = d[2]; yaw = d[3]; pitch = d[4]; sel = (int)d[5];
    if (sel < 0 || sel >= NHOT) sel = 0;
    for (hi = 0; hi < NHOT; hi++) { int hv = (int)d[6 + hi]; if (hv >= 0 && hv < NBLK) hot[hi] = hv; }
    for (hi = 0; hi < BAGN; hi++) { int bv = (int)d[NOLD + hi]; bag[hi] = (bv > 0 && bv < NBLK) ? bv : 0; }
    hp = (int)d[6 + NHOT];
    if (hp < 1 || hp > 10) hp = 10;
    for (hi = 0; hi < 32; hi++) have[hi] = (int)d[7 + NHOT + hi];
    for (hi = 0; hi < NITEM0; hi++) item[hi] = (int)d[NMID + hi];
    for (hi = 0; hi < 3; hi++) { item[SEEDS + hi] = (int)d[NV3 + hi]; bed[hi] = d[NV3 + 3 + hi]; }
    food = (int)d[NMID + 23] - 1;
    if (food < 0 || food > 10) food = 10;
    for (hi = 0; hi < 8; hi++) have[32 + hi] = (int)d[NV4 + hi];
    for (hi = 0; hi < 40; hi++) store[hi] = (int)d[NV5 + hi];
    vy = 0; fly = 0;
    return 1;
}

static int raycast(int *hx, int *hy, int *hz, int *lx, int *ly, int *lz) {
    float fx = sinf(yaw) * cosf(pitch), fy = sinf(pitch), fz = -cosf(yaw) * cosf(pitch);
    float ox = px, oy = py + EYE, oz = pz, t;
    int cx = (int)floorf(ox), cy = (int)floorf(oy), cz = (int)floorf(oz);
    for (t = 0.0f; t < 6.0f; t += 0.04f) {
        int ix = (int)floorf(ox + fx * t), iy = (int)floorf(oy + fy * t), iz = (int)floorf(oz + fz * t);
        if (ix == cx && iy == cy && iz == cz) continue;
        if (inworld(ix, iy, iz) && world[ix][iy][iz] != AIR && world[ix][iy][iz] != WATER) {
            *hx = ix; *hy = iy; *hz = iz; *lx = cx; *ly = cy; *lz = cz;
            return 1;
        }
        cx = ix; cy = iy; cz = iz;
    }
    return 0;
}

// ---------- zombis ----------
#define NZ 4
static struct { float x, y, z, vy, cool, flash; int hp; float t, ax, ay, az; } zom[NZ];
static int zfree(float x, float y, float z) {
    int ix = (int)floorf(x), iz = (int)floorf(z);
    return !solid(blk(ix, (int)floorf(y + 0.05f), iz)) && !solid(blk(ix, (int)floorf(y + 1.5f), iz));
}
static void update_zombies(float dt, int night) {
    static float timer = 0;
    int i, y;
    timer += dt;
    for (i = 0; i < NZ; i++) {
        if (zom[i].hp <= 0) {                       // aparecer de noche
            if (!night || timer < 4.0f) continue;
            float a = (rand() % 628) / 100.0f, x = px + cosf(a) * 18.0f, z = pz + sinf(a) * 18.0f;
            if (x < 1 || z < 1 || x >= WX - 1 || z >= WZ - 1) continue;
            for (y = WY - 2; y > 0 && !solid(world[(int)x][y][(int)z]); y--) {}
            if (world[(int)x][y + 1][(int)z] == WATER) continue;
            zom[i].x = x; zom[i].z = z; zom[i].y = (float)(y + 1); zom[i].vy = 0; zom[i].hp = 3; zom[i].t = 0; zom[i].cool = 2.0f;
            timer = 0;
            continue;
        }
        float dx = px - zom[i].x, dz = pz - zom[i].z, d = sqrtf(dx * dx + dz * dz);
        if (d > 40.0f || (!night && (rand() % 200) == 0)) { zom[i].hp = 0; continue; }
        zom[i].cool -= dt; zom[i].flash -= dt;
        int kind = i % 3;
        float vel = kind == 2 ? 3.0f : 2.0f;
        if (zom[i].t > 0) {                        // flecha en vuelo
            zom[i].t -= dt;
            if (zom[i].t <= 0 && d < 14.0f && fabsf(px - zom[i].ax) + fabsf(pz - zom[i].az) < 1.2f) { hp--; hurt = 0.4f; }
        }
        if (kind == 1 && d < 12.0f && zom[i].cool <= 0) {
            zom[i].t = 0.6f; zom[i].cool = 2.5f; zom[i].ax = px; zom[i].ay = py + 1.0f; zom[i].az = pz;
        }
        if (d > (kind == 1 ? 7.0f : 0.8f)) {
            float nx = zom[i].x + dx / d * vel * dt, nz = zom[i].z + dz / d * vel * dt;
            if (zfree(nx, zom[i].y, nz)) { zom[i].x = nx; zom[i].z = nz; }
            else if (zom[i].vy == 0) zom[i].vy = 7.5f;
        }
        zom[i].vy -= 22.0f * dt;
        float ny = zom[i].y + zom[i].vy * dt;
        if (zfree(zom[i].x, ny, zom[i].z)) zom[i].y = ny;
        else { if (zom[i].vy < 0) zom[i].y = floorf(ny + 0.05f) + 1.0f; zom[i].vy = 0; }
        if (d < 1.1f && fabsf(py - zom[i].y) < 1.5f && zom[i].cool <= 0) { hp--; hurt = 0.4f; zom[i].cool = 1.2f; }
    }
}
static int hit_zombie(void) {
    float fx = sinf(yaw) * cosf(pitch), fy = sinf(pitch), fz = -cosf(yaw) * cosf(pitch);
    int i;
    for (i = 0; i < NZ; i++) {
        if (zom[i].hp <= 0) continue;
        float dx = zom[i].x - px, dy = zom[i].y + (i % 3 == 2 ? 0.4f : 1.0f) - (py + EYE), dz = zom[i].z - pz;
        float d = sqrtf(dx * dx + dy * dy + dz * dz);
        if (d < 3.5f && d > 0.01f && (dx * fx + dy * fy + dz * fz) / d > 0.88f) {
            zom[i].hp -= 1 + (item[SWORD] + item[SWORD + 1] + item[SWORD + 2] + item[SWORD + 3] > 0); zom[i].flash = 0.2f; zom[i].vy = 4.0f;
            return 1;
        }
    }
    return 0;
}
static void box(float x, float y, float z, float w, float h, unsigned int c) {
    CVtx *v = (CVtx *)sceGuGetMemory(36 * sizeof(CVtx));
    static const int ord[6] = {0, 1, 2, 0, 2, 3};
    int f, k;
    for (f = 0; f < 6; f++)
        for (k = 0; k < 6; k++) {
            const unsigned char *p = FC[f][ord[k]];
            CVtx *o = v + f * 6 + k;
            unsigned int sh = (unsigned int)(SH[f] * 255);
            o->c = 0xFF000000u | ((((c >> 16) & 255) * sh / 255) << 16) | ((((c >> 8) & 255) * sh / 255) << 8) | ((c & 255) * sh / 255);
            o->x = x + (p[0] - 0.5f) * w; o->y = y + p[1] * h; o->z = z + (p[2] - 0.5f) * w;
        }
    sceGumDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, 36, 0, v);
}

// ---------- supervivencia ----------
static int tier(int tool) {                    // 0 = nada, 1..4 = material
    int i;
    for (i = 3; i >= 0; i--) if (item[tool + i] > 0) return i + 1;
    return 0;
}
static int rocky(int b) { return b == STONE || b == COBBLE || b == BRICK || b == COAL || (b >= IRONORE && b <= DIAORE) || (b >= SANDSTONE && b <= FURNACE); }
static float hardness(int b) {
    if (isplant(b)) return 0.05f;
    if (rocky(b)) return 3.0f / (1.0f + 1.5f * tier(PICK));
    if (b == LOG || b == PLANKS || b == SHELF || b == TABLE || b == CHEST || b == BED) return 1.5f / (1.0f + tier(AXE));
    if (b == LEAVES || b == GLASS) return 0.25f;
    return 0.7f / (1.0f + tier(SHOVEL));
}
static void collect(int b) {                   // lo que suelta cada bloque
    int t = tier(PICK);
    if (b == TALLGRASS && rand() % 2) item[SEEDS]++;
    if (b == WHEAT0) item[SEEDS]++;
    if (b == WHEAT1) { item[WHEAT]++; item[SEEDS] += 1 + rand() % 2; }
    if (isplant(b) || b == GLASS) return;
    if (rocky(b) && (!t || (b == IRONORE && t < 2) || ((b == GOLDORE || b == DIAORE) && t < 3))) return;
    if (b == COAL) item[COALI]++;
    else if (b == DIAORE) item[DIAMOND]++;
    else have[b == GRASS ? DIRT : (b == STONE ? COBBLE : b)]++;
}
// codigo: < 100 = bloque, 100 + n = objeto
typedef struct { const char *name; short out, qty, a, na, b, nb, station; } Rec;
#define I(x) (100 + (x))
#define TOOLS(nm, t, mat, q, st) {nm " MADERA", I(t), 1, PLANKS, q, I(STICK), st, TABLE}, {nm " PIEDRA", I(t + 1), 1, COBBLE, q, I(STICK), st, TABLE}, \
    {nm " HIERRO", I(t + 2), 1, I(IRON), q, I(STICK), st, TABLE}, {nm " DIAMANTE", I(t + 3), 1, I(DIAMOND), q, I(STICK), st, TABLE}
static const Rec rec[] = {
    {"TABLAS", PLANKS, 4, LOG, 1, 0, 0, 0}, {"PALOS", I(STICK), 4, PLANKS, 2, 0, 0, 0},
    {"MESA", TABLE, 1, PLANKS, 4, 0, 0, 0}, {"HORNO", FURNACE, 1, COBBLE, 8, 0, 0, TABLE},
    TOOLS("PICO", PICK, 0, 3, 2), TOOLS("HACHA", AXE, 0, 3, 2), TOOLS("PALA", SHOVEL, 0, 1, 2), TOOLS("ESPADA", SWORD, 0, 2, 1),
    {"VIDRIO", GLASS, 1, SAND, 1, I(COALI), 1, FURNACE}, {"PIEDRA", STONE, 1, COBBLE, 1, I(COALI), 1, FURNACE},
    {"LINGOTE HIERRO", I(IRON), 1, IRONORE, 1, I(COALI), 1, FURNACE}, {"LINGOTE ORO", I(GOLD), 1, GOLDORE, 1, I(COALI), 1, FURNACE},
    {"ARENISCA", SANDSTONE, 1, SAND, 4, 0, 0, 0}, {"LADRILLO PIEDRA", SBRICK, 4, STONE, 4, 0, 0, TABLE},
    {"ESTANTERIA", SHELF, 1, PLANKS, 6, 0, 0, TABLE}, {"CAMA", BED, 1, PLANKS, 3, WOOLW, 3, TABLE},
    {"PAN", I(BREAD), 1, I(WHEAT), 3, 0, 0, TABLE},
    {"COFRE", CHEST, 1, PLANKS, 8, 0, 0, TABLE}};
#define NREC ((int)(sizeof(rec) / sizeof(rec[0])))
static int *stock(int code) { return code >= 100 ? &item[code - 100] : &have[code]; }
static int near_block(int b) {
    int x, y, z;
    for (x = -4; x <= 4; x++)
        for (y = -3; y <= 3; y++)
            for (z = -4; z <= 4; z++)
                if (inworld((int)px + x, (int)py + y, (int)pz + z) && world[(int)px + x][(int)py + y][(int)pz + z] == b) return 1;
    return 0;
}
static int can_craft(const Rec *r) {
    return *stock(r->a) >= r->na && (!r->nb || *stock(r->b) >= r->nb) && (!r->station || near_block(r->station));
}
static void craft(int i) {
    const Rec *r = &rec[i];
    if (!can_craft(r)) return;
    *stock(r->a) -= r->na;
    if (r->nb) *stock(r->b) -= r->nb;
    *stock(r->out) += r->qty;
}

// ---------- animales: 0 cerdo, 1 oveja, 2 vaca, 3 gallina ----------
#define NA 8
static struct { float x, y, z, vy, dir, think, flee; int hp, kind, walk; } ani[NA];
static void update_animals(float dt) {
    int i, y;
    for (i = 0; i < NA; i++) {
        float dx = ani[i].x - px, dz = ani[i].z - pz, d2 = dx * dx + dz * dz;
        if (ani[i].hp <= 0 || d2 > 48.0f * 48.0f) {     // aparecer en el pasto cercano
            int x = (int)px + rand() % 49 - 24, z = (int)pz + rand() % 49 - 24;
            ani[i].hp = 0;
            if (rand() % 60 || x < 1 || z < 1 || x >= WX - 1 || z >= WZ - 1) continue;
            for (y = WY - 3; y > 0 && !solid(world[x][y][z]); y--) {}
            if (world[x][y][z] != GRASS) continue;
            ani[i].x = x + 0.5f; ani[i].z = z + 0.5f; ani[i].y = y + 1.0f;
            ani[i].kind = i % 4; ani[i].hp = 3; ani[i].think = 0; ani[i].flee = 0; ani[i].vy = 0;
            continue;
        }
        ani[i].think -= dt; ani[i].flee -= dt;
        float speed = 1.0f;
        if (ani[i].flee > 0) { speed = 3.2f; ani[i].walk = 1; ani[i].dir = atan2f(dz, dx); }
        else if (hot[sel] == TALLGRASS && d2 < 100.0f) { ani[i].walk = d2 > 4.0f; ani[i].dir = atan2f(-dz, -dx); }   // siguen la hierba
        else if (ani[i].think <= 0) {
            ani[i].think = 1.0f + rand() % 4; ani[i].walk = rand() % 2; ani[i].dir = (rand() % 628) / 100.0f;
        }
        if (ani[i].walk) {
            float nx = ani[i].x + cosf(ani[i].dir) * speed * dt, nz = ani[i].z + sinf(ani[i].dir) * speed * dt;
            int ix = (int)floorf(nx), iy = (int)floorf(ani[i].y), iz = (int)floorf(nz);
            int danger = blk(ix, iy - 1, iz) == WATER || blk(ix, iy, iz) == WATER ||
                         (!solid(blk(ix, iy - 1, iz)) && !solid(blk(ix, iy - 2, iz)) && !solid(blk(ix, iy - 3, iz)));
            if (danger && ani[i].vy == 0) ani[i].dir += 2.5f;
            else if (zfree(nx, ani[i].y, nz)) { ani[i].x = nx; ani[i].z = nz; }
            else if (ani[i].vy == 0) { ani[i].vy = 7.0f; }
        }
        ani[i].vy -= 22.0f * dt;
        float ny = ani[i].y + ani[i].vy * dt;
        if (zfree(ani[i].x, ny, ani[i].z)) ani[i].y = ny;
        else { if (ani[i].vy < 0) ani[i].y = floorf(ny + 0.05f) + 1.0f; ani[i].vy = 0; }
    }
}
// animal en la mira (-1 = ninguno): se avanza por la linea de vision
static int aimed_animal(void) {
    float fx = sinf(yaw) * cosf(pitch), fy = sinf(pitch), fz = -cosf(yaw) * cosf(pitch), t;
    int i;
    for (t = 0.3f; t < 4.0f; t += 0.15f) {
        float x = px + fx * t, y = py + EYE + fy * t, z = pz + fz * t;
        if (solid(blk((int)floorf(x), (int)floorf(y), (int)floorf(z)))) break;
        for (i = 0; i < NA; i++) {
            float dx = x - ani[i].x, dz = z - ani[i].z;
            if (ani[i].hp > 0 && dx * dx + dz * dz < 0.6f && y > ani[i].y - 0.2f && y < ani[i].y + 1.5f) return i;
        }
    }
    return -1;
}
static int hit_animal(void) {
    int i = aimed_animal();
    if (i < 0) return 0;
    ani[i].hp -= 1 + (tier(SWORD) > 1); ani[i].flee = 4.0f; ani[i].vy = 4.5f;
    burst((int)floorf(ani[i].x), (int)floorf(ani[i].y + 0.5f), (int)floorf(ani[i].z), WOOLR);
    if (ani[i].hp <= 0 && survival) {
        if (ani[i].kind == 1) have[WOOLW]++;
        item[MEAT] += ani[i].kind == 2 ? 3 : 1;
    }
    return 1;
}
// caja girada segun el rumbo: f = adelante, s = lado, u = altura
static void obox(int a, float f, float u, float s2, float len, float h, float wid, unsigned int c) {
    CVtx *v = (CVtx *)sceGuGetMemory(36 * sizeof(CVtx));
    static const int ord[6] = {0, 1, 2, 0, 2, 3};
    float cd = cosf(ani[a].dir), sd = sinf(ani[a].dir);
    int fc, k;
    for (fc = 0; fc < 6; fc++)
        for (k = 0; k < 6; k++) {
            const unsigned char *p = FC[fc][ord[k]];
            CVtx *o = v + fc * 6 + k;
            unsigned int sh = (unsigned int)(SH[fc] * 255);
            float lf = f + (p[0] - 0.5f) * len, ls = s2 + (p[2] - 0.5f) * wid;
            o->c = 0xFF000000u | ((((c >> 16) & 255) * sh / 255) << 16) | ((((c >> 8) & 255) * sh / 255) << 8) | ((c & 255) * sh / 255);
            o->x = ani[a].x + cd * lf - sd * ls;
            o->y = ani[a].y + u + p[1] * h;
            o->z = ani[a].z + sd * lf + cd * ls;
        }
    sceGumDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, 36, 0, v);
}
static void draw_animals(void) {
    // cuerpo, cabeza, detalle (hocico o pico); medidas: patas, largo, alto, ancho, cabeza
    static const unsigned int body[4] = {0xFF9C9CF0u, 0xFFEAEAEAu, 0xFF2A3C5Au, 0xFFF4F4F4u};
    static const unsigned int head[4] = {0xFFA8A8F8u, 0xFF90A8C8u, 0xFF34486Au, 0xFFF4F4F4u};
    static const unsigned int nose[4] = {0xFF7070D0u, 0xFF607890u, 0xFFB0B8D8u, 0xFF10A0F0u};
    static const float dim[4][5] = {{0.3f, 0.9f, 0.5f, 0.55f, 0.45f}, {0.45f, 0.95f, 0.65f, 0.65f, 0.4f},
                                    {0.55f, 1.2f, 0.65f, 0.65f, 0.45f}, {0.2f, 0.45f, 0.35f, 0.35f, 0.25f}};
    int i, k;
    for (i = 0; i < NA; i++) {
        float dx = ani[i].x - px, dz = ani[i].z - pz;
        if (ani[i].hp <= 0 || dx * dx + dz * dz > 784.0f) continue;
        int t = ani[i].kind;
        const float *d = dim[t];
        unsigned int c = ani[i].flee > 3.7f ? 0xFF3030E0u : body[t];
        float swing = ani[i].walk ? sinf(cloudt * 9.0f) * 0.1f : 0.0f, hf = d[1] * 0.5f + d[4] * 0.3f, hu = d[0] + d[2] * 0.55f;
        for (k = 0; k < (t == 3 ? 2 : 4); k++)
            obox(i, t == 3 ? swing * (k ? 1 : -1) : ((k & 2) ? -0.35f : 0.35f) * d[1] + ((k == 0 || k == 3) ? swing : -swing), 0,
                 ((k & 1) ? 0.3f : -0.3f) * d[3], d[3] * 0.22f, d[0], d[3] * 0.22f, t == 3 ? nose[t] : head[t]);
        obox(i, 0, d[0], 0, d[1], d[2], d[3], c);
        obox(i, hf, hu, 0, d[4], d[4], d[4], head[t]);
        obox(i, hf + d[4] * 0.6f, hu + d[4] * 0.1f, 0, d[4] * 0.3f, d[4] * 0.35f, d[4] * 0.55f, nose[t]);
        for (k = -1; k <= 1; k += 2)        // ojos
            obox(i, hf + d[4] * 0.5f, hu + d[4] * 0.6f, k * d[4] * 0.3f, 0.04f, d[4] * 0.18f, d[4] * 0.18f, 0xFF101010u);
    }
}

static int *slot(int i) { return i < BAGN ? &bag[i] : &hot[i - BAGN]; }
static void stash(int b) {                     // guardar en el primer hueco
    int i;
    for (i = 0; i < BAGN + NHOT; i++) if (!*slot(i)) { *slot(i) = b; return; }
}
static void sync_inv(void) {                   // en supervivencia solo lo que tienes
    int i, b;
    for (i = 0; i < BAGN + NHOT; i++) if (*slot(i) && have[*slot(i)] <= 0) *slot(i) = 0;
    for (b = 1; b < NBLK; b++) {
        if (have[b] <= 0 || b == held) continue;
        for (i = 0; i < BAGN + NHOT && *slot(i) != b; i++) {}
        if (i == BAGN + NHOT) stash(b);
    }
}
static int page_item(int i) {                  // pagina 2: todos / crear
    if (survival) return 0;
    return i < 30 ? invitems[i] : 0;
}
static void config(int write) {
    char path[320], *s;
    FILE *f;
    int i;
    strcpy(path, savepath);
    s = strrchr(path, '/');
    strcpy(s ? s + 1 : path, "config.sav");
    f = fopen(path, write ? "wb" : "rb");
    if (!f) return;
    if (write) fwrite(opt, sizeof(int), NOPT, f);
    else if (fread(opt, sizeof(int), NOPT, f) != NOPT) opt[0] = 1;
    fclose(f);
    for (i = 0; i < NOPT; i++) if (opt[i] < 0 || opt[i] > (i < 2 ? 2 : 1)) opt[i] = (i < 2);
    rdist = opt[0];
}

static void start_game(int surv, int fresh) {
    char *s = strrchr(savepath, '/');
    int i, j;
    s = s ? s + 1 : savepath;
    survival = surv;
    strcpy(s, surv ? "surv.sav" : "world.sav");
    seed = sceKernelGetSystemTimeLow();
    srand(seed);
    memset(have, 0, sizeof(have));
    memset(item, 0, sizeof(item));
    memset(ani, 0, sizeof(ani));
    memset(bed, 0, sizeof(bed));
    memset(store, 0, sizeof(store));
    nflow = 0;
    food = 10;
    hp = 10; air = 10.0f; mining = 0; invopen = 0; pausa = 0; held = 0; page = 0;
    memset(bag, 0, sizeof(bag));
    for (i = 0; i < NHOT; i++) {
        static const int def[NHOT] = {GRASS, DIRT, STONE, COBBLE, SAND, LOG, LEAVES, PLANKS, BRICK, GLASS};
        hot[i] = surv ? 0 : def[i];
    }
    if (fresh || !load_game()) { gen_world(); spawn(); }
    for (i = 0; i < CX; i++)
        for (j = 0; j < CZ; j++) {
            if (chunks[i][j].v) free(chunks[i][j].v);
            chunks[i][j].v = 0; chunks[i][j].n = 0; chunks[i][j].nop = 0; chunks[i][j].dirty = 1;
        }
    memset(zom, 0, sizeof(zom));
}

// ---------- carga por zonas ----------
static void stream_chunks(float range) {
    int i, j, bi = -1, bj = 0, any = 0;
    float best = (range + 16.0f) * (range + 16.0f);
    for (i = 0; i < CX; i++)
        for (j = 0; j < CZ; j++) {
            Chunk *c = &chunks[i][j];
            float dx = i * CS + CS / 2 - px, dz = j * CS + CS / 2 - pz, d = dx * dx + dz * dz;
            if (d > (range + 40.0f) * (range + 40.0f)) {        // lejos: liberar memoria
                if (c->v) { free(c->v); c->v = 0; c->n = 0; c->nop = 0; }
                c->dirty = 1;
            } else if (c->dirty && c->v) { build_chunk(i, j); c->dirty = 0; any = 1; }
            else if (c->dirty && d < best) { best = d; bi = i; bj = j; }
        }
    if (bi >= 0) { build_chunk(bi, bj); chunks[bi][bj].dirty = 0; any = 1; }   // 1 nuevo por cuadro
    if (any) sceKernelDcacheWritebackAll();
}

// ---------- 2D ----------
static V2 *sp;
static int spn;
static void rect(int x, int y, int w, int h, unsigned int c) {
    sp[spn].c = c; sp[spn].x = x; sp[spn].y = y; sp[spn].z = 0; spn++;
    sp[spn].c = c; sp[spn].x = x + w; sp[spn].y = y + h; sp[spn].z = 0; spn++;
}

static void ivtx(Vtx *v, float x, float y, float u, float w, unsigned int c) {
    v->u = u; v->v = w; v->c = c; v->x = x; v->y = y; v->z = 0;
}
// cuatro esquinas en orden: arriba-izq, arriba-der, abajo-der, abajo-izq de la textura
static int iquad(Vtx *o, const float *p, int tile, unsigned int c) {
    static const int ord[6] = {0, 1, 2, 0, 2, 3};
    float u0 = (float)((tile % 8) * 16), v0 = (float)((tile / 8) * 16);
    int i;
    for (i = 0; i < 6; i++) {
        int k = ord[i];
        ivtx(o + i, p[k * 2], p[k * 2 + 1], u0 + ((k == 1 || k == 2) ? 16 : 0), v0 + (k >= 2 ? 16 : 0), c);
    }
    return 6;
}
static int icon(Vtx *o, int b, float x, float y, float s) {
    float h = s * 0.5f, cx = x + h, q = s * 0.25f;
    if (isplant(b)) {
        float p[8] = {x, y, x + s, y, x + s, y + s, x, y + s};
        return iquad(o, p, tile_of(b, 0), 0xFFFFFFFFu);
    }
    float top[8] = {x, y + q, cx, y, x + s, y + q, cx, y + h};
    float lf[8] = {x, y + q, cx, y + h, cx, y + s, x, y + s - q};
    float rt[8] = {cx, y + h, x + s, y + q, x + s, y + s - q, cx, y + s};
    int n = iquad(o, top, tile_of(b, 2), 0xFFFFFFFFu);
    n += iquad(o + n, lf, tile_of(b, 4), 0xFFC8C8C8u);
    n += iquad(o + n, rt, tile_of(b, 0), 0xFF969696u);
    return n;
}

// ---------- letras 3x5 ----------
static void text(int x, int y, const char *t, int z, unsigned int c) {
    static const unsigned short ab[26] = {025755, 065656, 034443, 065556, 074647, 074644, 034553, 055755, 072227, 011152, 055655, 044447, 057755,
        065555, 025552, 065644, 025573, 065655, 034216, 072222, 055557, 055552, 055775, 055255, 055222, 071247};
    static const unsigned short nu[10] = {075557, 026227, 071747, 071717, 055711, 074717, 074757, 071111, 075757, 075717};
    int i;
    for (; *t; t++, x += 4 * z) {
        int g = (*t >= 'A' && *t <= 'Z') ? ab[*t - 'A'] : (*t >= '0' && *t <= '9') ? nu[*t - '0'] : 0;
        for (i = 0; i < 15; i++)
            if (g & (1 << (14 - i))) rect(x + (i % 3) * z, y + (i / 3) * z, z, z, c);
    }
}
static void number(int x, int y, int v) {
    char b[16];
    snprintf(b, sizeof(b), "%d", v > 999 ? 999 : v);
    text(x, y, b, 2, 0xFFFFFFFFu);
}

// ---------- callbacks de salida ----------
static int exit_callback(int a1, int a2, void *c) { sceKernelExitGame(); return 0; }
static int callback_thread(SceSize args, void *argp) {
    int cb = sceKernelCreateCallback("Exit Callback", exit_callback, NULL);
    sceKernelRegisterExitCallback(cb);
    sceKernelSleepThreadCB();
    return 0;
}
static void setup_callbacks(void) {
    int t = sceKernelCreateThread("update_thread", callback_thread, 0x11, 0xFA0, 0, 0);
    if (t >= 0) sceKernelStartThread(t, 0, 0);
}

int main(int argc, char *argv[]) {
    int i, j;
    setup_callbacks();
    if (argc > 0 && argv[0]) {
        char *s;
        strncpy(savepath, argv[0], 280);
        savepath[280] = 0;
        s = strrchr(savepath, '/');
        if (s) strcpy(s + 1, "world.sav"); else strcpy(savepath, "world.sav");
    }

    sceGuInit();
    sceGuStart(GU_DIRECT, list);
    sceGuDrawBuffer(GU_PSM_5650, (void *)0, BUF_W);
    sceGuDispBuffer(SCR_W, SCR_H, (void *)0x88000, BUF_W);
    sceGuDepthBuffer((void *)0x110000, BUF_W);
    sceGuOffset(2048 - (SCR_W / 2), 2048 - (SCR_H / 2));
    sceGuViewport(2048, 2048, SCR_W, SCR_H);
    sceGuDepthRange(65535, 0);
    sceGuScissor(0, 0, SCR_W, SCR_H);
    sceGuEnable(GU_SCISSOR_TEST);
    sceGuEnable(GU_CLIP_PLANES);
    sceGuDepthFunc(GU_GEQUAL);
    sceGuFrontFace(GU_CW);
    sceGuShadeModel(GU_SMOOTH);
    {
        static const ScePspIMatrix4 dm = {{-4, 0, -3, 1}, {2, -2, 3, -1}, {-3, 1, -4, 0}, {3, -1, 2, -2}};
        sceGuSetDither(&dm);
        sceGuEnable(GU_DITHER);
    }
    sceGuFog(20.0f, 70.0f, SKY);
    sceGuFinish();
    sceGuSync(0, 0);
    sceDisplayWaitVblankStart();
    sceGuDisplay(GU_TRUE);

    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);

    gen_atlas();
    sceKernelDcacheWritebackAll();
    memset(chunks, 0, sizeof(chunks));
    config(0);
    start_game(0, 0);

    SceCtrlData pad;
    unsigned int prev = 0, last = sceKernelGetSystemTimeLow();
    float cool = 0, saveflash = 0, walk = 0;

    while (1) {
        unsigned int now = sceKernelGetSystemTimeLow();
        float dt = (now - last) / 1000000.0f;
        last = now;
        if (dt > 0.1f) dt = 0.1f;
        sceCtrlPeekBufferPositive(&pad, 1);
        unsigned int pressed = pad.Buttons & ~prev;
        prev = pad.Buttons;
        if (menu) {
            if (pressed & (PSP_CTRL_UP | PSP_CTRL_DOWN)) msel = !msel;
            if (pressed & (PSP_CTRL_CROSS | PSP_CTRL_SQUARE)) {
                start_game(msel == 0, (pressed & PSP_CTRL_SQUARE) != 0);
                menu = 0;
                prev = 0xFFFFFFFFu;
            }
            if (menu) yaw += 0.15f * dt;
            pad.Buttons = 0; pad.Lx = 128; pad.Ly = 128; pressed = 0;
        }
        if (!menu && (pressed & PSP_CTRL_START) && !invopen) { pausa = !pausa; psel = 0; pressed = 0; }
        if (pausa) {
            int d = (pressed & PSP_CTRL_RIGHT) ? 1 : ((pressed & PSP_CTRL_LEFT) ? -1 : 0);
            if (pressed & PSP_CTRL_UP) psel = (psel + NOPT + 2) % (NOPT + 3);
            if (pressed & PSP_CTRL_DOWN) psel = (psel + 1) % (NOPT + 3);
            if (psel >= 1 && psel <= NOPT) {
                int k = psel - 1, max = k < 2 ? 3 : 2;
                if (pressed & PSP_CTRL_CROSS) d = 1;
                if (d) { opt[k] = (opt[k] + d + max) % max; rdist = opt[0]; config(1); }
            } else if (pressed & PSP_CTRL_CROSS) {
                if (psel == 0) pausa = 0;
                else { save_game(); saveflash = 1.0f; if (psel == NOPT + 2) { menu = 1; pausa = 0; } }
            }
            if (pressed & PSP_CTRL_CIRCLE) pausa = 0;
        } else if (!menu) {
            int close = invopen && (pressed & (PSP_CTRL_SELECT | PSP_CTRL_CIRCLE | PSP_CTRL_START));
            if (close) { if (held) { stash(held); held = 0; } invopen = 0; pressed = 0; }
            else if (pressed & PSP_CTRL_SELECT) { invopen = 1; page = 0; pressed = 0; }
        }
        if (invopen) {
            static int rsel = 0;
            if (survival && page) {                   // lista de crafteo
                if (pressed & PSP_CTRL_UP) rsel = (rsel + NREC - 1) % NREC;
                if (pressed & PSP_CTRL_DOWN) rsel = (rsel + 1) % NREC;
                if (pressed & PSP_CTRL_CROSS) craft(rsel);
                pressed &= PSP_CTRL_LTRIGGER | PSP_CTRL_RTRIGGER;
            }
            recsel = rsel;
            int rows = page ? 3 : 4;
            if (pressed & (PSP_CTRL_LTRIGGER | PSP_CTRL_RTRIGGER)) { page = !page; icy = 0; rows = page ? 3 : 4; }
            if (pressed & PSP_CTRL_LEFT) icx = (icx + 9) % 10;
            if (pressed & PSP_CTRL_RIGHT) icx = (icx + 1) % 10;
            if (pressed & PSP_CTRL_UP) icy = (icy + rows - 1) % rows;
            if (pressed & PSP_CTRL_DOWN) icy = (icy + 1) % rows;
            if (pressed & PSP_CTRL_TRIANGLE) sel = (sel + 1) % NHOT;
            if (pressed & PSP_CTRL_SQUARE) sel = (sel + NHOT - 1) % NHOT;
            if (pressed & PSP_CTRL_CROSS) {
                int i2 = icy * 10 + icx;
                if (!page) { int *q = slot(i2), t = *q; *q = held; held = t; }     // tomar / dejar
                else if (page_item(i2)) {
                    hot[sel] = page_item(i2);
                }
            }
        }
        if (survival) sync_inv();
        if (invopen || pausa) { pad.Buttons = 0; pad.Lx = 128; pad.Ly = 128; pressed = 0; }
        if (pausa) dt = 0;

        // mirar (cruceta)
        if (pad.Buttons & PSP_CTRL_LEFT) yaw -= (1.2f + 0.8f * opt[1]) * dt;
        if (pad.Buttons & PSP_CTRL_RIGHT) yaw += (1.2f + 0.8f * opt[1]) * dt;
        if (pad.Buttons & PSP_CTRL_UP) pitch += (0.9f + 0.6f * opt[1]) * dt;
        if (pad.Buttons & PSP_CTRL_DOWN) pitch -= (0.9f + 0.6f * opt[1]) * dt;
        if (pitch > 1.5f) pitch = 1.5f;
        if (pitch < -1.5f) pitch = -1.5f;

        // hotbar y modos
        if (pressed & PSP_CTRL_TRIANGLE) sel = (sel + 1) % NHOT;
        if (pressed & PSP_CTRL_SQUARE) sel = (sel + NHOT - 1) % NHOT;
        if (pressed & PSP_CTRL_CROSS) {
            if (taptimer > 0 && !survival) { fly = !fly; taptimer = 0; } else taptimer = 0.3f;
        }
        if (taptimer > 0) taptimer -= dt;

        // movimiento
        float ax = (pad.Lx - 128) / 128.0f, ay = (pad.Ly - 128) / 128.0f;
        if (fabsf(ax) < 0.2f) ax = 0;
        if (fabsf(ay) < 0.2f) ay = 0;
        float sy = sinf(yaw), cy = cosf(yaw);
        int inwater = blk((int)floorf(px), (int)floorf(py + 0.4f), (int)floorf(pz)) == WATER;
        float speed = fly ? 12.0f : (inwater ? 2.5f : ((pad.Buttons & PSP_CTRL_CIRCLE) ? 6.5f : 4.5f));
        float dx = (sy * (-ay) + cy * ax) * speed * dt;
        float dz = (cy * ay + sy * ax) * speed * dt;
        int cross = pad.Buttons & PSP_CTRL_CROSS;
        if (fly) {
            vy = (cross ? 8.0f : 0.0f) - ((pad.Buttons & PSP_CTRL_CIRCLE) ? 8.0f : 0.0f);
        } else if (inwater) {
            vy -= 8.0f * dt;
            if (vy < -3.0f) vy = -3.0f;
            if (cross) vy = 3.5f;
        } else {
            vy -= 28.0f * dt;
            if (vy < -40.0f) vy = -40.0f;
            if (cross && onground) vy = 8.5f;
        }
        if (!collides(px + dx, py, pz)) px += dx;
        if (!collides(px, py, pz + dz)) pz += dz;
        float ny = py + vy * dt;
        onground = 0;
        if (!collides(px, ny, pz)) py = ny;
        else {
            if (survival && vy < -13.0f && !inwater) { hp -= 1 + (int)((-vy - 13.0f) / 2.5f); hurt = 0.4f; }
            if (vy < 0) { py = floorf(ny + 0.001f) + 1.0f; onground = 1; }
            vy = 0;
        }

        if (onground && (ax != 0 || ay != 0)) walk += dt * 9.0f;

        if (survival && !menu) {
            static float regen = 0, drown = 0;
            if (blk((int)floorf(px), (int)floorf(py + EYE), (int)floorf(pz)) == WATER) air -= dt;
            else air = 10.0f;
            if (air <= 0) { drown += dt; if (drown > 1.0f) { drown = 0; hp--; hurt = 0.4f; } }
            regen += dt;
            if (regen > 6.0f) { regen = 0; if (hp < 10 && food > 6) hp++; else if (food == 0 && hp > 1) hp--; }
            static float hunger = 0;
            hunger += dt;
            if (hunger > 40.0f) { hunger = 0; if (food > 0) food--; }
            if (hp <= 0) { food = 10; spawn();
                if (bed[1] > 0) { px = bed[0]; py = bed[1]; pz = bed[2]; }
                memset(zom, 0, sizeof(zom)); hp = 10; air = 10.0f; hurt = 1.0f; }
        }
        if (!opt[5]) memset(zom, 0, sizeof(zom));
        if (survival && !menu && !pausa && opt[5]) update_zombies(dt, cosf(tod * 6.2831853f) < -0.1f);
        if (!menu && !pausa) update_animals(dt);
        if (hurt > 0) hurt -= dt;

        if (!pausa) {
            static int gx = 0;
            int y, z;
            for (z = 0; z < WZ; z++)
                for (y = 1; y < WY; y++)
                    if (world[gx][y][z] == WHEAT0 && rand() % 25 == 0) { world[gx][y][z] = WHEAT1; mark(gx, z); }
            gx = (gx + 1) % WX;
        }

        update_water(dt);

        // romper / poner
        cool -= dt;
        tod += dt / 360.0f;
        if (tod >= 1.0f) tod -= 1.0f;
        if (opt[6]) tod = 0.0f;
        cloudt += dt;
        if (saveflash > 0) saveflash -= dt;
        {
            int hx, hy, hz, lx, ly, lz;
            int brk = pad.Buttons & PSP_CTRL_RTRIGGER, plc = pad.Buttons & PSP_CTRL_LTRIGGER;
            static int mx, my, mz;
            int hit = (brk || plc) && raycast(&hx, &hy, &hz, &lx, &ly, &lz);
            if ((pressed & PSP_CTRL_RTRIGGER) && ((survival && hit_zombie()) || hit_animal())) { brk = 0; hit = 0; cool = 0.3f; }
            if (plc && hit && world[hx][hy][hz] == BED) {          // dormir / punto de reaparicion
                if (pressed & PSP_CTRL_LTRIGGER) {
                    bed[0] = px; bed[1] = py; bed[2] = pz; saveflash = 1.0f;
                    if (cosf(tod * 6.2831853f) < 0.1f) { tod = 0.8f; memset(zom, 0, sizeof(zom)); }
                }
                plc = 0;
            } else if (survival && plc && hit && world[hx][hy][hz] == CHEST) {
                if (pressed & PSP_CTRL_LTRIGGER) {
                    int k;
                    if (hot[sel]) { store[hot[sel]] += have[hot[sel]]; have[hot[sel]] = 0; }      // guardar
                    else for (k = 1; k < NBLK; k++) { have[k] += store[k]; store[k] = 0; }        // sacar todo
                    saveflash = 1.0f;
                }
                plc = 0;
            } else if (survival && (pressed & PSP_CTRL_LTRIGGER) && !hot[sel]) {   // mano vacia
                if (hit && item[SEEDS] > 0 && ly == hy + 1 && world[lx][ly][lz] == AIR && (world[hx][hy][hz] == GRASS || world[hx][hy][hz] == DIRT)) {
                    set_block(lx, ly, lz, WHEAT0); item[SEEDS]--;
                } else if (food < 10 && (item[BREAD] > 0 || item[MEAT] > 0)) {
                    if (item[BREAD] > 0) item[BREAD]--; else item[MEAT]--;
                    food = food > 7 ? 10 : food + 3;
                }
            }
            if (!brk || !hit) mining = 0;
            if (brk && hit) {
                int t = world[hx][hy][hz], go = cool <= 0;
                if (survival) {                         // hay que mantener R
                    if (hx != mx || hy != my || hz != mz) { mining = 0; mx = hx; my = hy; mz = hz; }
                    if (t != BEDROCK) mining += dt / hardness(t);
                    go = mining >= 1.0f;
                }
                if (go) {
                    if (survival) collect(t);
                    burst(hx, hy, hz, t); set_block(hx, hy, hz, AIR); cool = 0.2f; mining = 0;
                }
            } else if (plc && hit && hot[sel] && cool <= 0 && (!survival || have[hot[sel]] > 0) &&
                       inworld(lx, ly, lz) && !solid(world[lx][ly][lz])) {
                int old = world[lx][ly][lz];
                world[lx][ly][lz] = hot[sel];
                if (collides(px, py, pz)) world[lx][ly][lz] = old;
                else { mark(lx, lz); cool = 0.2f; if (survival) have[hot[sel]]--; }
            }
        }

        stream_chunks(RD[rdist]);

        // ---------- dibujar ----------
        sceGuStart(GU_DIRECT, list);
        float sn = cosf(tod * 6.2831853f);
        float kd = sn * 2.0f + 0.6f;
        if (kd < 0) kd = 0;
        if (kd > 1) kd = 1;
        float sw = 1.0f - fabsf(sn) / 0.3f;
        if (sw < 0) sw = 0;
        sw *= 0.45f;
        float sr = 8 + 127 * kd, sg = 10 + 191 * kd, sb = 28 + 207 * kd;
        sr = sr * (1 - sw) + 240 * sw; sg = sg * (1 - sw) + 130 * sw; sb = sb * (1 - sw) + 70 * sw;
        unsigned int skycol = pack(sr, sg, sb);
        sceGuClearColor(skycol);
        sceGuClearDepth(0);
        sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
        sceGuEnable(GU_DEPTH_TEST);
        if (opt[2]) sceGuEnable(GU_FOG); else sceGuDisable(GU_FOG);
        int ew = blk((int)floorf(px), (int)floorf(py + EYE), (int)floorf(pz)) == WATER;
        float fdist = RD[rdist];
        if (ew) sceGuFog(1.0f, 24.0f, 0xFFAA501Eu);
        else sceGuFog(fdist * 0.45f, fdist * 0.95f, skycol);
        sceGuEnable(GU_BLEND);
        sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0);
        sceGuEnable(GU_ALPHA_TEST);
        sceGuAlphaFunc(GU_GREATER, 0, 0xff);
        sceGuTexMode(GU_PSM_8888, 0, 0, 0);
        sceGuTexImage(0, 128, 128, 128, atlas);
        sceGuTexFunc(GU_TFX_MODULATE, GU_TCC_RGBA);
        sceGuTexFilter(GU_NEAREST, GU_NEAREST);
        sceGuTexWrap(GU_CLAMP, GU_CLAMP);

        sceGumMatrixMode(GU_PROJECTION);
        sceGumLoadIdentity();
        sceGumPerspective(70.0f, 16.0f / 9.0f, 0.1f, 100.0f);

        float fx = sinf(yaw) * cosf(pitch), fy = sinf(pitch), fz = -cosf(yaw) * cosf(pitch);
        float rx = cosf(yaw), rz = sinf(yaw);               // derecha (y = 0)
        float ux = -rz * fy;                                // arriba = derecha x frente
        float uy = rz * fx - rx * fz;
        float uz = rx * fy;
        float ex = px, ey = py + EYE, ez = pz;
        ScePspFMatrix4 __attribute__((aligned(16))) m;
        m.x.x = rx;  m.x.y = ux;  m.x.z = -fx; m.x.w = 0;
        m.y.x = 0;   m.y.y = uy;  m.y.z = -fy; m.y.w = 0;
        m.z.x = rz;  m.z.y = uz;  m.z.z = -fz; m.z.w = 0;
        m.w.x = -(rx * ex + rz * ez);
        m.w.y = -(ux * ex + uy * ey + uz * ez);
        m.w.z = fx * ex + fy * ey + fz * ez;
        m.w.w = 1;
        sceGumMatrixMode(GU_VIEW);
        sceGumLoadMatrix(&m);
        sceGumMatrixMode(GU_MODEL);
        sceGumLoadIdentity();

        {   // sol y luna
            float am = tod * 6.2831853f, sdx = sinf(am), sdy = cosf(am);
            CVtx *sm = (CVtx *)sceGuGetMemory(12 * sizeof(CVtx));
            int o;
            sceGuDisable(GU_TEXTURE_2D);
            sceGuDisable(GU_DEPTH_TEST);
            sceGuDisable(GU_FOG);
            for (o = 0; o < 2; o++) {
                float dx2 = o ? -sdx : sdx, dy2 = o ? -sdy : sdy;
                float cxp = ex + dx2 * 90.0f, cyp = ey + dy2 * 90.0f, czp = ez, sz = o ? 6.0f : 8.0f;
                unsigned int col = o ? 0xFFF0E2DCu : 0xFF96F0FFu;
                CVtx *q = sm + o * 6;
                int k2;
                if (dy2 < -0.15f) continue;
                for (k2 = 0; k2 < 4; k2++) {
                    float sa = (k2 == 0 || k2 == 3) ? -sz : sz, sb2 = (k2 < 2) ? -sz : sz;
                    CVtx *v = &q[k2];
                    v->c = col;
                    v->x = cxp + rx * sa + ux * sb2;
                    v->y = cyp + uy * sb2;
                    v->z = czp + rz * sa + uz * sb2;
                }
                q[4] = q[0]; q[5] = q[2];
                sceGumDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, 6, 0, q);
            }
            sceGuEnable(GU_DEPTH_TEST);
            if (opt[2]) sceGuEnable(GU_FOG);
        }
        int ph;
        sceGuEnable(GU_TEXTURE_2D);
        for (ph = 0; ph < 2; ph++)                       // 0 = opacos, 1 = agua
            for (i = 0; i < CX; i++)
                for (j = 0; j < CZ; j++) {
                    Chunk *c = &chunks[i][j];
                    if (ph) sceGuDisable(GU_CULL_FACE);
                    else { sceGuFrontFace(GU_CCW); sceGuEnable(GU_CULL_FACE); }
                    if (ph) sceGuEnable(GU_BLEND); else sceGuDisable(GU_BLEND);
                    if (!c->v || c->n == 0) continue;
                    float ddx = i * CS + CS / 2 - px, ddz = j * CS + CS / 2 - pz;
                    if (ddx * ddx + ddz * ddz > (fdist + 12.0f) * (fdist + 12.0f)) continue;
                    float fd = ddx * sy - ddz * cy, rd2 = ddx * cy + ddz * sy;
                    if (fd < -14.0f || fabsf(rd2) > 1.4f * fd + 24.0f) continue;
                    int off = ph ? c->nop : 0, end = ph ? c->n : c->nop;
                    for (; off < end; off += 30000) {
                        int cnt = end - off;
                        if (cnt > 30000) cnt = 30000;
                        sceGumDrawArray(GU_TRIANGLES, GU_TEXTURE_32BITF | GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, cnt, 0, c->v + off);
                    }
                }
        sceGuDisable(GU_CULL_FACE);
        sceGuFrontFace(GU_CW);
        draw_near(ex, ey, ez);
        sceGuEnable(GU_BLEND);
        sceGuDisable(GU_TEXTURE_2D);

        for (i = 0; i < NZ && !menu; i++) {
            if (zom[i].hp <= 0) continue;
            int red = zom[i].flash > 0;
            float x = zom[i].x, y = zom[i].y, z = zom[i].z;
            if (i % 3 == 2) {                      // arana
                unsigned int c = red ? 0xFF3030E0u : 0xFF282830u;
                int k;
                box(x, y + 0.2f, z, 0.8f, 0.45f, c);
                box(x + (px > x ? 0.45f : -0.45f), y + 0.25f, z, 0.4f, 0.35f, 0xFF202060u);
                for (k = 0; k < 4; k++) box(x + ((k & 1) ? 0.55f : -0.55f), y, z + ((k & 2) ? 0.35f : -0.35f), 0.14f, 0.4f, c);
            } else {
                int sk = i % 3 == 1;
                box(x, y, z, sk ? 0.22f : 0.36f, 0.7f, red ? 0xFF3030E0u : (sk ? 0xFFB0B0B0u : 0xFF804030u));
                box(x, y + 0.7f, z, sk ? 0.36f : 0.52f, 0.62f, red ? 0xFF3030E0u : (sk ? 0xFFC8C8C8u : 0xFF909020u));
                box(x, y + 1.32f, z, 0.46f, 0.46f, red ? 0xFF3030E0u : (sk ? 0xFFE0E0E0u : 0xFF409860u));
            }
            if (zom[i].t > 0) {
                float f = 1.0f - zom[i].t / 0.6f;
                box(x + (zom[i].ax - x) * f, y + 1.2f + (zom[i].ay - y - 1.2f) * f, z + (zom[i].az - z) * f, 0.12f, 0.12f, 0xFF305080u);
            }
        }

        if (!menu) draw_animals();

        {   // particulas
            CVtx *pv = (CVtx *)sceGuGetMemory(NPART * 6 * sizeof(CVtx));
            int pn = 0, k;
            for (i = 0; i < NPART; i++) {
                if (part[i].life <= 0) continue;
                part[i].life -= dt;
                part[i].vy -= 12.0f * dt;
                part[i].x += part[i].vx * dt; part[i].y += part[i].vy * dt; part[i].z += part[i].vz * dt;
                for (k = 0; k < 6; k++) {
                    static const float cr[6][2] = {{-1, -1}, {1, -1}, {1, 1}, {-1, -1}, {1, 1}, {-1, 1}};
                    float a = cr[k][0] * 0.05f, u = cr[k][1] * 0.05f;
                    pv[pn].c = part[i].c;
                    pv[pn].x = part[i].x + rx * a + ux * u;
                    pv[pn].y = part[i].y + uy * u;
                    pv[pn].z = part[i].z + rz * a + uz * u;
                    pn++;
                }
            }
            if (pn && opt[4]) sceGumDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, pn, 0, pv);
        }

        // contorno del bloque apuntado
        {
            int hx, hy, hz, lx, ly, lz;
            if (raycast(&hx, &hy, &hz, &lx, &ly, &lz)) {
                CVtx *lv = (CVtx *)sceGuGetMemory(24 * sizeof(CVtx));
                int n = 0, a, bit;
                for (a = 0; a < 8; a++)
                    for (bit = 0; bit < 3; bit++) {
                        if (a & (1 << bit)) continue;
                        int b2 = a | (1 << bit), e;
                        for (e = 0; e < 2; e++) {
                            int cc = e ? b2 : a;
                            lv[n].c = 0xFF000000u;
                            lv[n].x = hx + ((cc & 1) ? 1.01f : -0.01f);
                            lv[n].y = hy + ((cc & 2) ? 1.01f : -0.01f);
                            lv[n].z = hz + ((cc & 4) ? 1.01f : -0.01f);
                            n++;
                        }
                    }
                sceGumDrawArray(GU_LINES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, 24, 0, lv);
            }
        }

        // nubes
        {
            float cs = 12.0f, ox = cloudt * 1.5f, yy = WY + 8.0f;
            int gx, gz, cn = 0, cxc = (int)floorf((px + ox) / cs), czc = (int)floorf(pz / cs);
            CVtx *cv = (CVtx *)sceGuGetMemory(300 * 6 * sizeof(CVtx));
            for (gx = -8; gx <= 8; gx++)
                for (gz = -8; gz <= 8; gz++) {
                    int ix = cxc + gx, iz = czc + gz;
                    if (vnoise(ix * 0.35f, iz * 0.35f) < 0.58f) continue;
                    float x0 = ix * cs - ox, z0 = iz * cs;
                    cv[cn].c = cv[cn + 1].c = cv[cn + 2].c = cv[cn + 3].c = cv[cn + 4].c = cv[cn + 5].c = 0xB4FFFFFFu;
                    cv[cn].x = x0;      cv[cn].y = yy;      cv[cn].z = z0;
                    cv[cn + 1].x = x0 + cs; cv[cn + 1].y = yy; cv[cn + 1].z = z0;
                    cv[cn + 2].x = x0 + cs; cv[cn + 2].y = yy; cv[cn + 2].z = z0 + cs;
                    cv[cn + 3] = cv[cn];
                    cv[cn + 4] = cv[cn + 2];
                    cv[cn + 5].x = x0;  cv[cn + 5].y = yy;  cv[cn + 5].z = z0 + cs;
                    cn += 6;
                }
            if (cn > 0 && opt[3]) sceGumDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, cn, 0, cv);
        }

        // HUD
        sceGuDisable(GU_DEPTH_TEST);
        sceGuDisable(GU_FOG);
        sp = (V2 *)sceGuGetMemory(1024 * sizeof(V2));
        spn = 0;
        {
            int da = (int)((1.0f - kd) * 150.0f);
            if (da > 0) rect(0, 0, SCR_W, SCR_H, ((unsigned int)da << 24) | 0x00300A0Au);
            if (ew) rect(0, 0, SCR_W, SCR_H, 0x6EC06A1Eu);
        }
        {
            unsigned int mc = aimed_animal() >= 0 ? 0xFF3030FFu : 0xFFFFFFFFu;
            rect(234, 135, 12, 2, mc);
            rect(239, 130, 2, 12, mc);
        }
        if (invopen) {
            rect(64, 22, 352, 176, 0xE0303030u);
            if (!(survival && page))
            for (i = 0; i < (page ? 30 : BAGN + NHOT); i++) {
                int bx = 70 + (i % 10) * 34, by = 46 + (i / 10) * 34 + (i >= BAGN ? 8 : 0);
                rect(bx, by, 32, 32, (i % 10 == icx && i / 10 == icy) ? 0xFFFFFFFFu : (i == BAGN + sel ? 0xFF40E0FFu : 0xFF808080u));
                rect(bx + 2, by + 2, 28, 28, 0xFF404040u);
            }
        }
        rect(86, SCR_H - 40, 308, 36, 0x80000000u);
        for (i = 0; i < NHOT; i++) {
            int x = 90 + i * 30, y = SCR_H - 36;
            rect(x, y, 28, 28, i == sel ? 0xFFFFFFFF : 0xFF404040);
            rect(x + 2, y + 2, 24, 24, 0xFF202020);
        }
        if (fly) rect(4, 4, 10, 10, 0xFFFFC040);
        if (saveflash > 0) rect(18, 4, 10, 10, 0xFF40FF40);
        sceGuDrawArray(GU_SPRITES, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, spn, 0, sp);
        {
            Vtx *tv = (Vtx *)sceGuGetMemory((BAGN + NHOT + 2) * 18 * sizeof(Vtx));
            int cnt = 0;
            for (i = 0; i < NHOT && !menu && !invopen; i++)
                if (hot[i]) cnt += icon(tv + cnt, hot[i], (float)(90 + i * 30 + 3), (float)(SCR_H - 36 + 3), 22.0f);
            if (invopen) {
                for (i = 0; i < (page ? 30 : BAGN + NHOT); i++) {
                    int it = page ? page_item(i) : *slot(i);
                    if (it) cnt += icon(tv + cnt, it, (float)(70 + (i % 10) * 34 + 3), (float)(46 + (i / 10) * 34 + (i >= BAGN ? 8 : 0) + 3), 26.0f);
                }
                if (held) cnt += icon(tv + cnt, held, (float)(70 + icx * 34 + 14), (float)(46 + icy * 34 - 6), 26.0f);
            } else if (!menu && !pausa && hot[sel]) {       // bloque en la mano
                float bob = sinf(walk) * 4.0f + (cool > 0 ? cool * 80.0f : 0.0f);
                cnt += icon(tv + cnt, hot[sel], 408.0f, 196.0f + bob, 64.0f);
            }
            sceGuEnable(GU_TEXTURE_2D);
            sceGuDrawArray(GU_TRIANGLES, GU_TEXTURE_32BITF | GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_2D, cnt, 0, tv);
        }

        sceGuDisable(GU_TEXTURE_2D);
        sp = (V2 *)sceGuGetMemory(8000 * sizeof(V2));
        spn = 0;
        if (menu) {
            rect(0, 0, SCR_W, SCR_H, 0x70000000u);
            text(132, 40, "MINICRAFT", 6, 0xFF40E0FFu);
            for (i = 0; i < 2; i++) {
                rect(140, 110 + i * 40, 200, 30, msel == i ? 0xFF40A040u : 0xFF505050u);
                text(i ? 193 : 189, 118 + i * 40, i ? "CREATIVO" : "SUPERVIVENCIA", 3 - !i, 0xFFFFFFFFu);
            }
            text(144, 210, "X JUGAR   CUADRADO NUEVO", 2, 0xFFFFFFFFu);
        } else {
            if (invopen) {
                text(70, 30, page ? (survival ? "CREAR" : "TODOS LOS BLOQUES") : "MI INVENTARIO", 2, 0xFFFFFFFFu);
                text(326, 32, "L R CAMBIAR", 2, 0xFFC0C0C0u);
                if (survival)
                    for (i = 0; i < (page ? 0 : BAGN + NHOT); i++) {
                        int it = page ? page_item(i) : *slot(i);
                        if (it) number(70 + (i % 10) * 34 + 3, 46 + (i / 10) * 34 + (i >= BAGN ? 8 : 0) + 20, have[it]);
                    }
                if (survival && page) {
                    int top = recsel < 4 ? 0 : (recsel > NREC - 4 ? NREC - 7 : recsel - 3), k;
                    for (k = 0; k < 7; k++) {
                        const Rec *r = &rec[top + k];
                        int y = 50 + k * 18;
                        if (top + k == recsel) rect(68, y - 3, 344, 16, 0xFF707070u);
                        text(72, y, r->name, 2, can_craft(r) ? 0xFF60FF60u : 0xFF909090u);
                        number(210, y, *stock(r->out));
                    }
                    const Rec *r = &rec[recsel];
                    static const char *iname[NITEM] = {[STICK] = "PALOS", [COALI] = "CARBON", [IRON] = "HIERRO", [DIAMOND] = "DIAMANTE", [WHEAT] = "TRIGO"};
                    static const char *bname[NBLK] = {[LOG] = "TRONCO", [PLANKS] = "TABLAS", [COBBLE] = "ROCA", [SAND] = "ARENA", [STONE] = "PIEDRA", [IRONORE] = "MENA HIERRO", [GOLDORE] = "MENA ORO", [WOOLW] = "LANA"};
                    number(250, 60, r->na); text(272, 60, r->a >= 100 ? iname[r->a - 100] : bname[r->a], 2, 0xFFFFFFFFu);
                    if (r->nb) { number(250, 76, r->nb); text(272, 76, r->b >= 100 ? iname[r->b - 100] : bname[r->b], 2, 0xFFFFFFFFu); }
                    if (r->station) text(250, 100, r->station == TABLE ? "CERCA DE MESA" : "CERCA DE HORNO", 2, 0xFF40E0FFu);
                    text(72, 180, "X CREAR", 2, 0xFFFFFFFFu);
                }
            }
            if (survival && !invopen && !pausa) {
                for (i = 0; i < NHOT; i++) if (hot[i]) number(90 + i * 30 + 3, SCR_H - 17, have[hot[i]]);
                for (i = 0; i < 10; i++) rect(90 + i * 12, SCR_H - 52, 9, 9, i < hp ? 0xFF3030E0u : 0xFF303030u);
                for (i = 0; i < 10; i++) rect(274 + i * 12, SCR_H - 52, 9, 9, i < food ? 0xFF3080C0u : 0xFF303030u);
                text(4, 24, "CARNE", 2, 0xFFFFFFFFu); number(60, 24, item[MEAT]);
                text(4, 38, "PAN", 2, 0xFFFFFFFFu); number(60, 38, item[BREAD]);
                text(4, 52, "SEMILLA", 2, 0xFFFFFFFFu); number(70, 52, item[SEEDS]);
                if (air < 10.0f && air > 0) rect(274, SCR_H - 64, (int)(air * 12), 8, 0xFFFFC060u);
                if (mining > 0) rect(220, 150, (int)(mining * 40), 4, 0xFFFFFFFFu);
                if (hurt > 0) rect(0, 0, SCR_W, SCR_H, 0x500000FFu);
            }
        }
        if (pausa) {
            static const char *name[NOPT + 3] = {"CONTINUAR", "DISTANCIA", "CAMARA", "NIEBLA", "NUBES", "PARTICULAS", "ZOMBIS", "SIEMPRE DIA", "GUARDAR", "GUARDAR Y SALIR"};
            static const char *lv[3] = {"BAJA", "MEDIA", "ALTA"};
            rect(0, 0, SCR_W, SCR_H, 0xA0000000u);
            text(210, 14, "PAUSA", 3, 0xFF40E0FFu);
            for (i = 0; i < NOPT + 3; i++) {
                int y = 40 + i * 22;
                rect(100, y, 280, 19, psel == i ? 0xFF40A040u : 0xFF505050u);
                text(108, y + 4, name[i], 2, 0xFFFFFFFFu);
                if (i >= 1 && i <= NOPT) text(320, y + 4, i <= 2 ? lv[opt[i - 1]] : (opt[i - 1] ? "SI" : "NO"), 2, 0xFFFFFFFFu);
            }
        }
        {
            static int frames = 0, fps = 0;
            static unsigned int t0 = 0;
            frames++;
            if (now - t0 >= 1000000u) { fps = frames; frames = 0; t0 = now; }
            text(420, 4, "FPS", 2, 0xFFFFFFFFu);
            number(448, 4, fps);
        }
        if (spn) sceGuDrawArray(GU_SPRITES, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, spn, 0, sp);

        sceGuFinish();
        sceGuSync(0, 0);
        sceDisplayWaitVblankStart();
        sceGuSwapBuffers();
    }
    return 0;
}
