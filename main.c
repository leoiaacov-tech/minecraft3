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
#define WX 96
#define WY 48
#define WZ 96
#define CS 16
#define CX (WX / CS)
#define CZ (WZ / CS)
#define WATER_LEVEL 14
#define NHOT 10
#define NSAVE (6 + NHOT)
#define INVC 8
#define INVR 3
#define EYE 1.62f
#define SKY 0xFFEBC987u

enum { AIR, GRASS, DIRT, STONE, SAND, LOG, LEAVES, PLANKS, BRICK, WATER, SNOW, COBBLE, GLASS, COAL, GRAVEL, BEDROCK, WOOLW, WOOLR, WOOLB, WOOLY, SHELF, TALLGRASS, FLOWR, FLOWY, NBLK };
#define isplant(b) ((b) >= TALLGRASS && (b) <= FLOWY)

static unsigned char world[WX][WY][WZ];
static int hot[NHOT] = {GRASS, DIRT, STONE, COBBLE, SAND, LOG, LEAVES, PLANKS, BRICK, GLASS};
static const int invitems[INVC * INVR] = {
    GRASS, DIRT, STONE, COBBLE, SAND, GRAVEL, SNOW, COAL,
    LOG, LEAVES, PLANKS, BRICK, GLASS, SHELF, BEDROCK, WATER,
    WOOLW, WOOLR, WOOLB, WOOLY, TALLGRASS, FLOWR, FLOWY, 0};
static const float RD[3] = {45.0f, 65.0f, 85.0f};
static int invopen = 0, icx = 0, icy = 0, rdist = 1;
static float taptimer = 0.0f;

typedef struct { float u, v; unsigned int c; float x, y, z; } Vtx;
typedef struct { unsigned int c; float x, y, z; } CVtx;
typedef struct { unsigned int c; short x, y, z; } V2;
typedef struct { Vtx *v; int n; int nop; int dirty; } Chunk;
static Chunk chunks[CX][CZ];

static unsigned int __attribute__((aligned(16))) list[262144];
static char savepath[300] = "world.sav";
static unsigned int seed = 1337;
static unsigned int __attribute__((aligned(16))) atlas[128 * 64];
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
                if (y < hh - 3) b = (y < hh - 6 && h2(x, y, z) > 0.985f) ? COAL : STONE;
                else if (y < hh) b = (hh >= 31) ? STONE : DIRT;
                else if (hh <= WATER_LEVEL + 1) b = (hh <= WATER_LEVEL - 1 && vnoise(x * 0.12f, z * 0.12f) > 0.55f) ? GRAVEL : SAND;
                else if (hh >= 36) b = SNOW;
                else if (hh >= 31) b = STONE;
                else b = GRASS;
                if (y == 0) b = BEDROCK;
                world[x][y][z] = b;
            }
            for (y = hh + 1; y <= WATER_LEVEL; y++) world[x][y][z] = WATER;
        }
    for (i = 0; i < 300; i++) {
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
    for (t = 0; t < 26; t++)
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
    }
    return 3;
}
static void tile_uv(int t, float *u0, float *v0, float *u1, float *v1) {
    float tx = (float)((t % 8) * 16), ty = (float)((t / 8) * 16);
    *u0 = (tx + 0.02f) / 128.0f; *u1 = (tx + 15.98f) / 128.0f;
    *v0 = (ty + 0.02f) / 64.0f;  *v1 = (ty + 15.98f) / 64.0f;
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
    for (x = bx - 2; x <= bx + 2; x++)
        for (y = by - 2; y <= by + 2; y++)
            for (z = bz - 2; z <= bz + 2; z++) {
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
    int x0 = cx * CS, z0 = cz * CS, pass, phase, x, y, z, f, k, n = 0;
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
                            n += 12;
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
static void set_block(int x, int y, int z, int b) {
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
    fwrite(world, 1, sizeof(world), f);
    fwrite(d, sizeof(float), NSAVE, f);
    fclose(f);
}
static int load_game(void) {
    FILE *f = fopen(savepath, "rb");
    if (!f) return 0;
    float d[NSAVE];
    long sz;
    int hi;
    fseek(f, 0, SEEK_END);
    sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz != (long)(sizeof(world) + NSAVE * sizeof(float))) { fclose(f); return 0; }
    int ok = fread(world, 1, sizeof(world), f) == sizeof(world) && fread(d, sizeof(float), NSAVE, f) == NSAVE;
    fclose(f);
    if (!ok) return 0;
    px = d[0]; py = d[1]; pz = d[2]; yaw = d[3]; pitch = d[4]; sel = (int)d[5];
    if (sel < 0 || sel >= NHOT) sel = 0;
    for (hi = 0; hi < NHOT; hi++) { int hv = (int)d[6 + hi]; if (hv > 0 && hv < NBLK) hot[hi] = hv; }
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
    sceGuDrawBuffer(GU_PSM_8888, (void *)0, BUF_W);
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
    sceGuFog(20.0f, 70.0f, SKY);
    sceGuFinish();
    sceGuSync(0, 0);
    sceDisplayWaitVblankStart();
    sceGuDisplay(GU_TRUE);

    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);

    seed = sceKernelGetSystemTimeLow();
    srand(seed);
    gen_atlas();
    sceKernelDcacheWritebackAll();
    memset(chunks, 0, sizeof(chunks));
    gen_world();
    spawn();
    load_game();
    for (i = 0; i < CX; i++) for (j = 0; j < CZ; j++) chunks[i][j].dirty = 1;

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
        if (pressed & PSP_CTRL_START) invopen = !invopen;
        else if (invopen && (pressed & PSP_CTRL_CIRCLE)) invopen = 0;
        if (invopen) {
            if (pressed & PSP_CTRL_LEFT) icx = (icx + INVC - 1) % INVC;
            if (pressed & PSP_CTRL_RIGHT) icx = (icx + 1) % INVC;
            if (pressed & PSP_CTRL_UP) icy = (icy + INVR - 1) % INVR;
            if (pressed & PSP_CTRL_DOWN) icy = (icy + 1) % INVR;
            if ((pressed & PSP_CTRL_CROSS) && invitems[icy * INVC + icx]) hot[sel] = invitems[icy * INVC + icx];
            if (pressed & PSP_CTRL_TRIANGLE) sel = (sel + 1) % NHOT;
            if (pressed & PSP_CTRL_SQUARE) sel = (sel + NHOT - 1) % NHOT;
            if ((pressed & PSP_CTRL_LTRIGGER) && rdist > 0) rdist--;
            if ((pressed & PSP_CTRL_RTRIGGER) && rdist < 2) rdist++;
            pad.Buttons = 0; pad.Lx = 128; pad.Ly = 128; pressed = 0;
        }

        // mirar (cruceta)
        if (pad.Buttons & PSP_CTRL_LEFT) yaw -= 2.0f * dt;
        if (pad.Buttons & PSP_CTRL_RIGHT) yaw += 2.0f * dt;
        if (pad.Buttons & PSP_CTRL_UP) pitch += 1.5f * dt;
        if (pad.Buttons & PSP_CTRL_DOWN) pitch -= 1.5f * dt;
        if (pitch > 1.5f) pitch = 1.5f;
        if (pitch < -1.5f) pitch = -1.5f;

        // hotbar y modos
        if (pressed & PSP_CTRL_TRIANGLE) sel = (sel + 1) % NHOT;
        if (pressed & PSP_CTRL_SQUARE) sel = (sel + NHOT - 1) % NHOT;
        if (pressed & PSP_CTRL_CROSS) {
            if (taptimer > 0) { fly = !fly; taptimer = 0; } else taptimer = 0.3f;
        }
        if (taptimer > 0) taptimer -= dt;
        if (pressed & PSP_CTRL_SELECT) { save_game(); saveflash = 1.0f; }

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
            if (vy < 0) { py = floorf(ny + 0.001f) + 1.0f; onground = 1; }
            vy = 0;
        }

        if (onground && (ax != 0 || ay != 0)) walk += dt * 9.0f;

        // romper / poner
        cool -= dt;
        tod += dt / 360.0f;
        if (tod >= 1.0f) tod -= 1.0f;
        cloudt += dt;
        if (saveflash > 0) saveflash -= dt;
        {
            int hx, hy, hz, lx, ly, lz;
            int brk = pad.Buttons & PSP_CTRL_RTRIGGER, plc = pad.Buttons & PSP_CTRL_LTRIGGER;
            if (((pressed & (PSP_CTRL_RTRIGGER | PSP_CTRL_LTRIGGER)) || cool <= 0) && (brk || plc)) {
                if (raycast(&hx, &hy, &hz, &lx, &ly, &lz)) {
                    if (brk) { burst(hx, hy, hz, world[hx][hy][hz]); set_block(hx, hy, hz, AIR); cool = 0.2f; }
                    else if (inworld(lx, ly, lz) && !solid(world[lx][ly][lz])) {
                        int old = world[lx][ly][lz];
                        world[lx][ly][lz] = hot[sel];
                        if (collides(px, py, pz)) world[lx][ly][lz] = old;
                        else { mark(lx, lz); cool = 0.2f; }
                    }
                }
            }
        }

        // reconstruir mallas modificadas
        int any = 0;
        for (i = 0; i < CX; i++)
            for (j = 0; j < CZ; j++)
                if (chunks[i][j].dirty) { build_chunk(i, j); chunks[i][j].dirty = 0; any = 1; }
        if (any) sceKernelDcacheWritebackAll();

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
        sceGuEnable(GU_FOG);
        int ew = blk((int)floorf(px), (int)floorf(py + EYE), (int)floorf(pz)) == WATER;
        float fdist = RD[rdist];
        if (ew) sceGuFog(1.0f, 24.0f, 0xFFAA501Eu);
        else sceGuFog(fdist * 0.35f, fdist * 0.95f, skycol);
        sceGuEnable(GU_BLEND);
        sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0);
        sceGuEnable(GU_ALPHA_TEST);
        sceGuAlphaFunc(GU_GREATER, 0, 0xff);
        sceGuTexMode(GU_PSM_8888, 0, 0, 0);
        sceGuTexImage(0, 128, 64, 128, atlas);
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
            sceGuEnable(GU_FOG);
        }
        int ph;
        sceGuEnable(GU_TEXTURE_2D);
        for (ph = 0; ph < 2; ph++)                       // 0 = opacos, 1 = agua
            for (i = 0; i < CX; i++)
                for (j = 0; j < CZ; j++) {
                    Chunk *c = &chunks[i][j];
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
        draw_near(ex, ey, ez);
        sceGuDisable(GU_TEXTURE_2D);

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
            if (pn) sceGumDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, pn, 0, pv);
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
            if (cn > 0) sceGumDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, cn, 0, cv);
        }

        // HUD
        sceGuDisable(GU_DEPTH_TEST);
        sceGuDisable(GU_FOG);
        sp = (V2 *)sceGuGetMemory(256 * sizeof(V2));
        spn = 0;
        {
            int da = (int)((1.0f - kd) * 150.0f);
            if (da > 0) rect(0, 0, SCR_W, SCR_H, ((unsigned int)da << 24) | 0x00300A0Au);
            if (ew) rect(0, 0, SCR_W, SCR_H, 0x6EC06A1Eu);
        }
        rect(234, 135, 12, 2, 0xFFFFFFFF);
        rect(239, 130, 2, 12, 0xFFFFFFFF);
        if (invopen) {
            int ix, iy, kk;
            rect(96, 36, 288, 122, 0xC8101010u);
            for (iy = 0; iy < INVR; iy++)
                for (ix = 0; ix < INVC; ix++) {
                    int bx = 104 + ix * 34, by = 44 + iy * 36;
                    rect(bx, by, 32, 32, (ix == icx && iy == icy) ? 0xFFFFFFFFu : 0xFF505050u);
                    rect(bx + 2, by + 2, 28, 28, 0xFF202020u);
                }
            for (kk = 0; kk < 3; kk++) rect(330 + kk * 16, 150, 12, 4, kk <= rdist ? 0xFF40FF40u : 0xFF404040u);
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
            Vtx *tv = (Vtx *)sceGuGetMemory((NHOT + INVC * INVR + 1) * 18 * sizeof(Vtx));
            int cnt = 0;
            for (i = 0; i < NHOT; i++)
                cnt += icon(tv + cnt, hot[i], (float)(90 + i * 30 + 3), (float)(SCR_H - 36 + 3), 22.0f);
            if (invopen) {
                int ix, iy;
                for (iy = 0; iy < INVR; iy++)
                    for (ix = 0; ix < INVC; ix++) {
                        int it = invitems[iy * INVC + ix];
                        if (it) cnt += icon(tv + cnt, it, (float)(104 + ix * 34 + 3), (float)(44 + iy * 36 + 3), 26.0f);
                    }
            } else {                                        // bloque en la mano
                float bob = sinf(walk) * 4.0f + (cool > 0 ? cool * 80.0f : 0.0f);
                cnt += icon(tv + cnt, hot[sel], 408.0f, 196.0f + bob, 64.0f);
            }
            sceGuEnable(GU_TEXTURE_2D);
            sceGuDrawArray(GU_TRIANGLES, GU_TEXTURE_32BITF | GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_2D, cnt, 0, tv);
        }

        sceGuFinish();
        sceGuSync(0, 0);
        sceDisplayWaitVblankStart();
        sceGuSwapBuffers();
    }
    return 0;
}
