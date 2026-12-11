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
#define WX 64
#define WY 32
#define WZ 64
#define CS 16
#define CX (WX / CS)
#define CZ (WZ / CS)
#define WATER_LEVEL 10
#define EYE 1.62f
#define SKY 0xFFEBC987u

enum { AIR, GRASS, DIRT, STONE, SAND, LOG, LEAVES, PLANKS, BRICK, WATER, NBLK };

static unsigned char world[WX][WY][WZ];
static const unsigned char colTop[NBLK][3] = {
    {0, 0, 0}, {95, 170, 60}, {134, 96, 67}, {125, 125, 125}, {219, 207, 142},
    {160, 130, 80}, {50, 130, 40}, {170, 130, 80}, {150, 60, 50}, {50, 100, 220}};
static const unsigned char colSide[NBLK][3] = {
    {0, 0, 0}, {134, 96, 67}, {134, 96, 67}, {125, 125, 125}, {219, 207, 142},
    {102, 78, 48}, {50, 130, 40}, {170, 130, 80}, {150, 60, 50}, {50, 100, 220}};
static const int hot[8] = {GRASS, DIRT, STONE, SAND, LOG, LEAVES, PLANKS, BRICK};

typedef struct { unsigned int c; float x, y, z; } Vtx;
typedef struct { unsigned int c; short x, y, z; } V2;
typedef struct { Vtx *v; int n; int dirty; } Chunk;
static Chunk chunks[CX][CZ];

static unsigned int __attribute__((aligned(16))) list[262144];
static char savepath[300] = "world.sav";
static unsigned int seed = 1337;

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
static float jit(int x, int y, int z) {
    unsigned int h = (unsigned int)x * 73856093u ^ (unsigned int)y * 19349663u ^ (unsigned int)z * 83492791u;
    h = (h ^ (h >> 13)) * 1274126177u;
    return 0.92f + 0.16f * (((h >> 8) & 255) / 255.0f);
}
static unsigned int pack(float r, float g, float b) {
    if (r > 255) r = 255;
    if (g > 255) g = 255;
    if (b > 255) b = 255;
    return 0xFF000000u | ((unsigned int)b << 16) | ((unsigned int)g << 8) | (unsigned int)r;
}
static unsigned int packc(const unsigned char *c) { return pack(c[0], c[1], c[2]); }

static int blk(int x, int y, int z) {
    if (y < 0) return STONE;
    if (y >= WY) return AIR;
    if (x < 0 || x >= WX || z < 0 || z >= WZ) return STONE;
    return world[x][y][z];
}
static int solid(int b) { return b != AIR && b != WATER; }
static int inworld(int x, int y, int z) { return x >= 0 && x < WX && y >= 0 && y < WY && z >= 0 && z < WZ; }

// ---------- mundo ----------
static void gen_world(void) {
    int x, y, z, i;
    memset(world, 0, sizeof(world));
    for (x = 0; x < WX; x++)
        for (z = 0; z < WZ; z++) {
            int hh = (int)(6 + vnoise(x * 0.04f, z * 0.04f) * 14 + vnoise(x * 0.12f, z * 0.12f) * 4);
            if (hh > WY - 8) hh = WY - 8;
            for (y = 0; y <= hh; y++) {
                int b;
                if (y < hh - 3) b = STONE;
                else if (y < hh) b = DIRT;
                else b = (hh <= WATER_LEVEL + 1) ? SAND : GRASS;
                world[x][y][z] = b;
            }
            for (y = hh + 1; y <= WATER_LEVEL; y++) world[x][y][z] = WATER;
        }
    for (i = 0; i < 140; i++) {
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
    return n == AIR || n == WATER;
}

static void build_chunk(int cx, int cz) {
    Chunk *c = &chunks[cx][cz];
    int x0 = cx * CS, z0 = cz * CS, pass, x, y, z, f, k, n;
    if (c->v) { free(c->v); c->v = 0; }
    c->n = 0;
    for (pass = 0; pass < 2; pass++) {
        n = 0;
        for (x = x0; x < x0 + CS; x++)
            for (y = 0; y < WY; y++)
                for (z = z0; z < z0 + CS; z++) {
                    int b = world[x][y][z];
                    if (!b) continue;
                    for (f = 0; f < 6; f++) {
                        if (!face_visible(b, blk(x + DX[f], y + DY[f], z + DZ[f]))) continue;
                        if (pass == 1) {
                            Vtx q[4];
                            float sh = SH[f] * jit(x, y, z);
                            for (k = 0; k < 4; k++) {
                                const unsigned char *p = FC[f][k], *cc;
                                if (f == 2) cc = colTop[b];
                                else if (b == GRASS && p[1] == 1) cc = colTop[b];
                                else cc = colSide[b];
                                q[k].c = pack(cc[0] * sh, cc[1] * sh, cc[2] * sh);
                                q[k].x = (float)(x + p[0]);
                                q[k].y = (float)y + ((b == WATER && p[1]) ? 0.88f : (float)p[1]);
                                q[k].z = (float)(z + p[2]);
                            }
                            c->v[n] = q[0]; c->v[n + 1] = q[1]; c->v[n + 2] = q[2];
                            c->v[n + 3] = q[0]; c->v[n + 4] = q[2]; c->v[n + 5] = q[3];
                        }
                        n += 6;
                    }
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
static void set_block(int x, int y, int z, int b) { world[x][y][z] = b; mark(x, z); }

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
    int x = WX / 2, z = WZ / 2, y;
    for (y = WY - 1; y > 0 && world[x][y][z] == AIR; y--) {}
    px = x + 0.5f; pz = z + 0.5f; py = (float)(y + 1);
    vy = 0; yaw = 0; pitch = 0; sel = 0; fly = 0;
}

static void save_game(void) {
    FILE *f = fopen(savepath, "wb");
    if (!f) return;
    float d[6] = {px, py, pz, yaw, pitch, (float)sel};
    fwrite(world, 1, sizeof(world), f);
    fwrite(d, sizeof(float), 6, f);
    fclose(f);
}
static int load_game(void) {
    FILE *f = fopen(savepath, "rb");
    if (!f) return 0;
    float d[6];
    int ok = fread(world, 1, sizeof(world), f) == sizeof(world) && fread(d, sizeof(float), 6, f) == 6;
    fclose(f);
    if (!ok) return 0;
    px = d[0]; py = d[1]; pz = d[2]; yaw = d[3]; pitch = d[4]; sel = (int)d[5];
    if (sel < 0 || sel > 7) sel = 0;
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
        if (inworld(ix, iy, iz) && solid(world[ix][iy][iz])) {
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
    memset(chunks, 0, sizeof(chunks));
    gen_world();
    spawn();
    load_game();
    for (i = 0; i < CX; i++) for (j = 0; j < CZ; j++) chunks[i][j].dirty = 1;

    SceCtrlData pad;
    unsigned int prev = 0, last = sceKernelGetSystemTimeLow();
    float cool = 0, saveflash = 0;

    while (1) {
        unsigned int now = sceKernelGetSystemTimeLow();
        float dt = (now - last) / 1000000.0f;
        last = now;
        if (dt > 0.1f) dt = 0.1f;
        sceCtrlPeekBufferPositive(&pad, 1);
        unsigned int pressed = pad.Buttons & ~prev;
        prev = pad.Buttons;

        // mirar (cruceta)
        if (pad.Buttons & PSP_CTRL_LEFT) yaw -= 2.0f * dt;
        if (pad.Buttons & PSP_CTRL_RIGHT) yaw += 2.0f * dt;
        if (pad.Buttons & PSP_CTRL_UP) pitch += 1.5f * dt;
        if (pad.Buttons & PSP_CTRL_DOWN) pitch -= 1.5f * dt;
        if (pitch > 1.5f) pitch = 1.5f;
        if (pitch < -1.5f) pitch = -1.5f;

        // hotbar y modos
        if (pressed & PSP_CTRL_TRIANGLE) sel = (sel + 1) % 8;
        if (pressed & PSP_CTRL_SQUARE) sel = (sel + 7) % 8;
        if (pressed & PSP_CTRL_START) fly = !fly;
        if (pressed & PSP_CTRL_SELECT) { save_game(); saveflash = 1.0f; }

        // movimiento
        float ax = (pad.Lx - 128) / 128.0f, ay = (pad.Ly - 128) / 128.0f;
        if (fabsf(ax) < 0.2f) ax = 0;
        if (fabsf(ay) < 0.2f) ay = 0;
        float sy = sinf(yaw), cy = cosf(yaw);
        int inwater = blk((int)floorf(px), (int)floorf(py + 0.4f), (int)floorf(pz)) == WATER;
        float speed = fly ? 12.0f : (inwater ? 2.5f : 4.5f);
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

        // romper / poner
        cool -= dt;
        if (saveflash > 0) saveflash -= dt;
        {
            int hx, hy, hz, lx, ly, lz;
            int brk = pad.Buttons & PSP_CTRL_RTRIGGER, plc = pad.Buttons & PSP_CTRL_LTRIGGER;
            if (((pressed & (PSP_CTRL_RTRIGGER | PSP_CTRL_LTRIGGER)) || cool <= 0) && (brk || plc)) {
                if (raycast(&hx, &hy, &hz, &lx, &ly, &lz)) {
                    if (brk) { set_block(hx, hy, hz, AIR); cool = 0.2f; }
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
        sceGuClearColor(SKY);
        sceGuClearDepth(0);
        sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
        sceGuEnable(GU_DEPTH_TEST);
        sceGuEnable(GU_FOG);

        sceGumMatrixMode(GU_PROJECTION);
        sceGumLoadIdentity();
        sceGumPerspective(70.0f, 16.0f / 9.0f, 0.3f, 120.0f);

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

        for (i = 0; i < CX; i++)
            for (j = 0; j < CZ; j++) {
                Chunk *c = &chunks[i][j];
                if (!c->v || c->n == 0) continue;
                float ddx = i * CS + CS / 2 - px, ddz = j * CS + CS / 2 - pz;
                if (ddx * ddx + ddz * ddz > 100.0f * 100.0f) continue;
                if (ddx * sy - ddz * cy < -24.0f) continue;
                int off;
                for (off = 0; off < c->n; off += 30000) {
                    int cnt = c->n - off;
                    if (cnt > 30000) cnt = 30000;
                    sceGumDrawArray(GU_TRIANGLES, GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D, cnt, 0, c->v + off);
                }
            }

        // contorno del bloque apuntado
        {
            int hx, hy, hz, lx, ly, lz;
            if (raycast(&hx, &hy, &hz, &lx, &ly, &lz)) {
                Vtx *lv = (Vtx *)sceGuGetMemory(24 * sizeof(Vtx));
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

        // HUD
        sceGuDisable(GU_DEPTH_TEST);
        sceGuDisable(GU_FOG);
        sp = (V2 *)sceGuGetMemory(96 * sizeof(V2));
        spn = 0;
        rect(234, 135, 12, 2, 0xFFFFFFFF);
        rect(239, 130, 2, 12, 0xFFFFFFFF);
        for (i = 0; i < 8; i++) {
            int x = 121 + i * 30, y = SCR_H - 36;
            rect(x, y, 28, 28, i == sel ? 0xFFFFFFFF : 0xFF404040);
            rect(x + 2, y + 2, 24, 10, packc(colTop[hot[i]]));
            rect(x + 2, y + 12, 24, 14, packc(colSide[hot[i]]));
        }
        if (fly) rect(4, 4, 10, 10, 0xFFFFC040);
        if (saveflash > 0) rect(18, 4, 10, 10, 0xFF40FF40);
        sceGuDrawArray(GU_SPRITES, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, spn, 0, sp);

        sceGuFinish();
        sceGuSync(0, 0);
        sceDisplayWaitVblankStart();
        sceGuSwapBuffers();
    }
    return 0;
}
