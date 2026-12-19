import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230436 : CertTree := (.conflictDup 1 4 6 9)
theorem t230436_ok : checkTreeNode 11 72 19 [1,7,18,3,6,4,11,5,12,2] [] [] t230436 = true := by
  decide +kernel
def t230435 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230435_ok : checkTreeNode 11 72 19 [1,7,0,3,6,4,11,5,12,2] [18] [] t230435 = true := by
  decide +kernel
def t230058 : CertTree := (.branch false t230435 [(2,t230436)])
theorem t230058_ok : checkTreeNode 11 72 18 [1,7,0,3,6,4,11,5,12,2] [] [] t230058 = true := by
  dsimp only [t230058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230435_ok,t230436_ok]
  decide +kernel
def t229133 : CertTree := (.advance 7 9 t230058)
theorem t229133_ok : checkTreeNode 11 72 17 [1,7,0,3,6,4,11,5,12,2] [] [] t229133 = true := by
  dsimp only [t229133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230058_ok]
  decide +kernel
def t226990 : CertTree := (.advance 6 8 t229133)
theorem t226990_ok : checkTreeNode 11 72 16 [1,7,0,3,6,4,11,5,12,2] [] [] t226990 = true := by
  dsimp only [t226990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229133_ok]
  decide +kernel
def t222867 : CertTree := (.advance 5 7 t226990)
theorem t222867_ok : checkTreeNode 11 72 15 [1,7,0,3,6,4,11,5,12,2] [] [] t222867 = true := by
  dsimp only [t222867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226990_ok]
  decide +kernel
def t222866 : CertTree := (.conflictDup 4 7 7 10)
theorem t222866_ok : checkTreeNode 11 72 15 [1,6,0,3,5,4,14,10,11,2] [] [] t222866 = true := by
  decide +kernel
def t222865 : CertTree := (.conflictDup 1 4 7 10)
theorem t222865_ok : checkTreeNode 11 72 15 [1,6,14,3,5,4,0,10,11,2] [] [] t222865 = true := by
  decide +kernel
def t222864 : CertTree := (.dual 1 [] [])
theorem t222864_ok : checkTreeNode 11 72 15 [1,6,0,3,5,4,0,10,11,2] [14] [] t222864 = true := by
  decide +kernel
def t213228 : CertTree := (.conflictDup 5 8 8 10)
theorem t213228_ok : checkTreeNode 11 72 14 [1,7,9,3,0,4,6,5,13,2] [] [] t213228 = true := by
  decide +kernel
def t213227 : CertTree := (.conflictDup 0 3 4 6)
theorem t213227_ok : checkTreeNode 11 72 14 [1,7,9,3,13,4,6,5,0,2] [] [] t213227 = true := by
  decide +kernel
def t213226 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t213226_ok : checkTreeNode 11 72 14 [1,7,9,3,0,4,6,5,0,2] [13] [] t213226 = true := by
  decide +kernel
def t213225 : CertTree := (.advance 8 10 t222867)
theorem t213225_ok : checkTreeNode 11 72 14 [1,7,0,3,6,4,11,5,12,2] [] [] t213225 = true := by
  dsimp only [t213225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222867_ok]
  decide +kernel
def t213224 : CertTree := (.conflictDup 1 4 7 10)
theorem t213224_ok : checkTreeNode 11 72 14 [1,11,7,3,0,4,5,13,6,2] [] [] t213224 = true := by
  decide +kernel
def t213223 : CertTree := (.conflictDup 0 4 4 7)
theorem t213223_ok : checkTreeNode 11 72 14 [1,11,7,3,13,4,5,0,6,2] [] [] t213223 = true := by
  decide +kernel
def t213222 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213222_ok : checkTreeNode 11 72 14 [1,11,7,3,0,4,5,0,6,2] [13] [] t213222 = true := by
  decide +kernel
def t213221 : CertTree := (.conflictDup 0 4 6 8)
theorem t213221_ok : checkTreeNode 11 72 14 [1,6,8,3,0,4,5,13,10,2] [] [] t213221 = true := by
  decide +kernel
def t213220 : CertTree := (.conflictDup 1 4 4 6)
theorem t213220_ok : checkTreeNode 11 72 14 [1,6,8,3,13,4,5,0,10,2] [] [] t213220 = true := by
  decide +kernel
def t213219 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213219_ok : checkTreeNode 11 72 14 [1,6,8,3,0,4,5,0,10,2] [13] [] t213219 = true := by
  decide +kernel
def t213218 : CertTree := (.branch false t222864 [(2,t222865),(6,t222866)])
theorem t213218_ok : checkTreeNode 11 72 14 [1,6,0,3,5,4,0,10,11,2] [] [] t213218 = true := by
  dsimp only [t213218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222864_ok,t222865_ok,t222866_ok]
  decide +kernel
def t213217 : CertTree := (.conflictDup 5 7 8 10)
theorem t213217_ok : checkTreeNode 11 72 14 [1,6,0,3,5,4,11,10,13,2] [] [] t213217 = true := by
  decide +kernel
def t213216 : CertTree := (.conflictDup 2 5 6 8)
theorem t213216_ok : checkTreeNode 11 72 14 [1,6,13,3,5,4,11,10,0,2] [] [] t213216 = true := by
  decide +kernel
def t213215 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t213215_ok : checkTreeNode 11 72 14 [1,6,0,3,5,4,11,10,0,2] [13] [] t213215 = true := by
  decide +kernel
def t213214 : CertTree := (.conflictDup 0 4 7 9)
theorem t213214_ok : checkTreeNode 11 72 14 [1,11,5,3,0,4,6,13,7,2] [] [] t213214 = true := by
  decide +kernel
def t213213 : CertTree := (.conflictDup 0 3 4 6)
theorem t213213_ok : checkTreeNode 11 72 14 [1,11,5,3,13,4,6,0,7,2] [] [] t213213 = true := by
  decide +kernel
def t213212 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213212_ok : checkTreeNode 11 72 14 [1,11,5,3,0,4,6,0,7,2] [13] [] t213212 = true := by
  decide +kernel
def t194229 : CertTree := (.branch false t213226 [(4,t213227),(8,t213228)])
theorem t194229_ok : checkTreeNode 11 72 13 [1,7,9,3,0,4,6,5,0,2] [] [] t194229 = true := by
  dsimp only [t194229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213226_ok,t213227_ok,t213228_ok]
  decide +kernel
def t194228 : CertTree := (.advance 3 6 t213225)
theorem t194228_ok : checkTreeNode 11 72 13 [1,7,0,3,6,4,11,5,12,2] [] [] t194228 = true := by
  dsimp only [t194228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213225_ok]
  decide +kernel
def t194227 : CertTree := (.conflictDup 0 3 5 8)
theorem t194227_ok : checkTreeNode 11 72 13 [1,7,12,3,6,4,11,5,0,2] [] [] t194227 = true := by
  decide +kernel
def t194226 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194226_ok : checkTreeNode 11 72 13 [1,7,0,3,6,4,11,5,0,2] [12] [] t194226 = true := by
  decide +kernel
def t194225 : CertTree := (.conflictDup 3 6 7 10)
theorem t194225_ok : checkTreeNode 11 72 13 [1,0,7,3,12,4,5,11,6,2] [] [] t194225 = true := by
  decide +kernel
def t194224 : CertTree := (.conflictDup 1 3 7 10)
theorem t194224_ok : checkTreeNode 11 72 13 [1,12,7,3,0,4,5,11,6,2] [] [] t194224 = true := by
  decide +kernel
def t194223 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194223_ok : checkTreeNode 11 72 13 [1,0,7,3,0,4,5,11,6,2] [12] [] t194223 = true := by
  decide +kernel
def t194222 : CertTree := (.conflictDup 4 7 7 10)
theorem t194222_ok : checkTreeNode 11 72 13 [1,0,7,3,11,4,5,12,6,2] [] [] t194222 = true := by
  decide +kernel
def t194221 : CertTree := (.conflictDup 0 3 4 7)
theorem t194221_ok : checkTreeNode 11 72 13 [1,12,7,3,11,4,5,0,6,2] [] [] t194221 = true := by
  decide +kernel
def t194220 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194220_ok : checkTreeNode 11 72 13 [1,0,7,3,11,4,5,0,6,2] [12] [] t194220 = true := by
  decide +kernel
def t194219 : CertTree := (.branch false t213222 [(4,t213223),(7,t213224)])
theorem t194219_ok : checkTreeNode 11 72 13 [1,11,7,3,0,4,5,0,6,2] [] [] t194219 = true := by
  dsimp only [t194219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213222_ok,t213223_ok,t213224_ok]
  decide +kernel
def t194218 : CertTree := (.conflictDup 1 4 7 10)
theorem t194218_ok : checkTreeNode 11 72 13 [1,7,10,3,0,4,5,6,12,2] [] [] t194218 = true := by
  decide +kernel
def t194217 : CertTree := (.conflictDup 3 5 5 8)
theorem t194217_ok : checkTreeNode 11 72 13 [1,7,10,3,12,4,5,6,0,2] [] [] t194217 = true := by
  decide +kernel
def t194216 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t194216_ok : checkTreeNode 11 72 13 [1,7,10,3,0,4,5,6,0,2] [12] [] t194216 = true := by
  decide +kernel
def t194215 : CertTree := (.conflictDup 4 7 7 10)
theorem t194215_ok : checkTreeNode 11 72 13 [1,6,0,3,12,4,5,11,8,2] [] [] t194215 = true := by
  decide +kernel
def t194214 : CertTree := (.conflictDup 1 4 7 10)
theorem t194214_ok : checkTreeNode 11 72 13 [1,6,12,3,0,4,5,11,8,2] [] [] t194214 = true := by
  decide +kernel
def t194213 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t194213_ok : checkTreeNode 11 72 13 [1,6,0,3,0,4,5,11,8,2] [12] [] t194213 = true := by
  decide +kernel
def t194212 : CertTree := (.conflictDup 4 7 7 9)
theorem t194212_ok : checkTreeNode 11 72 13 [1,6,0,3,11,4,5,12,8,2] [] [] t194212 = true := by
  decide +kernel
def t194211 : CertTree := (.conflictDup 2 4 4 6)
theorem t194211_ok : checkTreeNode 11 72 13 [1,6,12,3,11,4,5,0,8,2] [] [] t194211 = true := by
  decide +kernel
def t194210 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t194210_ok : checkTreeNode 11 72 13 [1,6,0,3,11,4,5,0,8,2] [12] [] t194210 = true := by
  decide +kernel
def t194209 : CertTree := (.conflictDup 1 4 7 9)
theorem t194209_ok : checkTreeNode 11 72 13 [1,6,11,3,0,4,5,12,8,2] [] [] t194209 = true := by
  decide +kernel
def t194208 : CertTree := (.conflictDup 0 4 4 7)
theorem t194208_ok : checkTreeNode 11 72 13 [1,6,11,3,12,4,5,0,8,2] [] [] t194208 = true := by
  decide +kernel
def t194207 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t194207_ok : checkTreeNode 11 72 13 [1,6,11,3,0,4,5,0,8,2] [12] [] t194207 = true := by
  decide +kernel
def t194206 : CertTree := (.branch false t213219 [(4,t213220),(7,t213221)])
theorem t194206_ok : checkTreeNode 11 72 13 [1,6,8,3,0,4,5,0,10,2] [] [] t194206 = true := by
  dsimp only [t194206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213219_ok,t213220_ok,t213221_ok]
  decide +kernel
def t194205 : CertTree := (.advance 8 10 t213218)
theorem t194205_ok : checkTreeNode 11 72 13 [1,6,0,3,5,4,0,10,11,2] [] [] t194205 = true := by
  dsimp only [t194205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213218_ok]
  decide +kernel
def t194204 : CertTree := (.branch false t213215 [(2,t213216),(8,t213217)])
theorem t194204_ok : checkTreeNode 11 72 13 [1,6,0,3,5,4,11,10,0,2] [] [] t194204 = true := by
  dsimp only [t194204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213215_ok,t213216_ok,t213217_ok]
  decide +kernel
def t194203 : CertTree := (.conflictDup 2 5 7 10)
theorem t194203_ok : checkTreeNode 11 72 13 [1,0,5,3,12,4,6,11,7,2] [] [] t194203 = true := by
  decide +kernel
def t194202 : CertTree := (.conflictDup 1 4 7 10)
theorem t194202_ok : checkTreeNode 11 72 13 [1,12,5,3,0,4,6,11,7,2] [] [] t194202 = true := by
  decide +kernel
def t194201 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194201_ok : checkTreeNode 11 72 13 [1,0,5,3,0,4,6,11,7,2] [12] [] t194201 = true := by
  decide +kernel
def t194200 : CertTree := (.branch false t213212 [(4,t213213),(7,t213214)])
theorem t194200_ok : checkTreeNode 11 72 13 [1,11,5,3,0,4,6,0,7,2] [] [] t194200 = true := by
  dsimp only [t194200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213212_ok,t213213_ok,t213214_ok]
  decide +kernel
def t165338 : CertTree := (.advance 2 4 t194229)
theorem t165338_ok : checkTreeNode 11 72 12 [1,7,9,3,0,4,6,5,0,2] [] [] t165338 = true := by
  dsimp only [t165338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194229_ok]
  decide +kernel
def t165337 : CertTree := (.conflictDup 3 6 8 10)
theorem t165337_ok : checkTreeNode 11 72 12 [1,7,0,3,6,4,0,5,11,2] [] [] t165337 = true := by
  decide +kernel
def t165336 : CertTree := (.branch false t194226 [(2,t194227),(8,t194228)])
theorem t165336_ok : checkTreeNode 11 72 12 [1,7,0,3,6,4,11,5,0,2] [] [] t165336 = true := by
  dsimp only [t165336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194226_ok,t194227_ok,t194228_ok]
  decide +kernel
def t165335 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t165335_ok : checkTreeNode 11 72 12 [1,7,11,3,6,4,0,5,0,2] [] [] t165335 = true := by
  decide +kernel
def t165334 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t165334_ok : checkTreeNode 11 72 12 [1,7,0,3,6,4,0,5,0,2] [11] [] t165334 = true := by
  decide +kernel
def t165333 : CertTree := (.branch false t194223 [(1,t194224),(4,t194225)])
theorem t165333_ok : checkTreeNode 11 72 12 [1,0,7,3,0,4,5,11,6,2] [] [] t165333 = true := by
  dsimp only [t165333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194223_ok,t194224_ok,t194225_ok]
  decide +kernel
def t165332 : CertTree := (.branch false t194220 [(1,t194221),(7,t194222)])
theorem t165332_ok : checkTreeNode 11 72 12 [1,0,7,3,11,4,5,0,6,2] [] [] t165332 = true := by
  dsimp only [t165332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194220_ok,t194221_ok,t194222_ok]
  decide +kernel
def t165331 : CertTree := (.advance 0 2 t194219)
theorem t165331_ok : checkTreeNode 11 72 12 [1,11,7,3,0,4,5,0,6,2] [] [] t165331 = true := by
  dsimp only [t165331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194219_ok]
  decide +kernel
def t165330 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t165330_ok : checkTreeNode 11 72 12 [1,0,7,3,0,4,5,0,6,2] [11] [] t165330 = true := by
  decide +kernel
def t165329 : CertTree := (.branch false t194216 [(4,t194217),(8,t194218)])
theorem t165329_ok : checkTreeNode 11 72 12 [1,7,10,3,0,4,5,6,0,2] [] [] t165329 = true := by
  dsimp only [t165329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194216_ok,t194217_ok,t194218_ok]
  decide +kernel
def t165328 : CertTree := (.branch false t194213 [(2,t194214),(4,t194215)])
theorem t165328_ok : checkTreeNode 11 72 12 [1,6,0,3,0,4,5,11,8,2] [] [] t165328 = true := by
  dsimp only [t165328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194213_ok,t194214_ok,t194215_ok]
  decide +kernel
def t165327 : CertTree := (.branch false t194210 [(2,t194211),(7,t194212)])
theorem t165327_ok : checkTreeNode 11 72 12 [1,6,0,3,11,4,5,0,8,2] [] [] t165327 = true := by
  dsimp only [t165327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194210_ok,t194211_ok,t194212_ok]
  decide +kernel
def t165326 : CertTree := (.branch false t194207 [(4,t194208),(7,t194209)])
theorem t165326_ok : checkTreeNode 11 72 12 [1,6,11,3,0,4,5,0,8,2] [] [] t165326 = true := by
  dsimp only [t165326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194207_ok,t194208_ok,t194209_ok]
  decide +kernel
def t165325 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t165325_ok : checkTreeNode 11 72 12 [1,6,0,3,0,4,5,0,8,2] [11] [] t165325 = true := by
  decide +kernel
def t165324 : CertTree := (.conflictDup 4 7 7 10)
theorem t165324_ok : checkTreeNode 11 72 12 [1,6,0,3,11,4,5,8,10,2] [] [] t165324 = true := by
  decide +kernel
def t165323 : CertTree := (.conflictDup 1 4 7 10)
theorem t165323_ok : checkTreeNode 11 72 12 [1,6,11,3,0,4,5,8,10,2] [] [] t165323 = true := by
  decide +kernel
def t165322 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t165322_ok : checkTreeNode 11 72 12 [1,6,0,3,0,4,5,8,10,2] [11] [] t165322 = true := by
  decide +kernel
def t165321 : CertTree := (.advance 8 10 t194206)
theorem t165321_ok : checkTreeNode 11 72 12 [1,6,8,3,0,4,5,0,10,2] [] [] t165321 = true := by
  dsimp only [t165321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194206_ok]
  decide +kernel
def t165320 : CertTree := (.advance 3 6 t194205)
theorem t165320_ok : checkTreeNode 11 72 12 [1,6,0,3,5,4,0,10,11,2] [] [] t165320 = true := by
  dsimp only [t165320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194205_ok]
  decide +kernel
def t165319 : CertTree := (.advance 3 6 t194204)
theorem t165319_ok : checkTreeNode 11 72 12 [1,6,0,3,5,4,11,10,0,2] [] [] t165319 = true := by
  dsimp only [t165319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194204_ok]
  decide +kernel
def t165318 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t165318_ok : checkTreeNode 11 72 12 [1,6,11,3,5,4,0,10,0,2] [] [] t165318 = true := by
  decide +kernel
def t165317 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t165317_ok : checkTreeNode 11 72 12 [1,6,0,3,5,4,0,10,0,2] [11] [] t165317 = true := by
  decide +kernel
def t165316 : CertTree := (.conflictDup 4 6 7 10)
theorem t165316_ok : checkTreeNode 11 72 12 [1,0,5,3,11,4,10,6,7,2] [] [] t165316 = true := by
  decide +kernel
def t165315 : CertTree := (.conflictDup 1 3 6 8)
theorem t165315_ok : checkTreeNode 11 72 12 [1,11,5,3,0,4,10,6,7,2] [] [] t165315 = true := by
  decide +kernel
def t165314 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165314_ok : checkTreeNode 11 72 12 [1,0,5,3,0,4,10,6,7,2] [11] [] t165314 = true := by
  decide +kernel
def t165313 : CertTree := (.branch false t194201 [(1,t194202),(4,t194203)])
theorem t165313_ok : checkTreeNode 11 72 12 [1,0,5,3,0,4,6,11,7,2] [] [] t165313 = true := by
  dsimp only [t165313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194201_ok,t194202_ok,t194203_ok]
  decide +kernel
def t165312 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t165312_ok : checkTreeNode 11 72 12 [1,0,5,3,11,4,6,0,7,2] [] [] t165312 = true := by
  decide +kernel
def t165311 : CertTree := (.advance 0 2 t194200)
theorem t165311_ok : checkTreeNode 11 72 12 [1,11,5,3,0,4,6,0,7,2] [] [] t165311 = true := by
  dsimp only [t165311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194200_ok]
  decide +kernel
def t165310 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t165310_ok : checkTreeNode 11 72 12 [1,0,5,3,0,4,6,0,7,2] [11] [] t165310 = true := by
  decide +kernel
def t128758 : CertTree := (.advance 6 8 t165338)
theorem t128758_ok : checkTreeNode 11 72 11 [1,7,9,3,0,4,6,5,0,2] [] [] t128758 = true := by
  dsimp only [t128758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165338_ok]
  decide +kernel
def t128757 : CertTree := (.branch false t165334 [(2,t165335),(6,t165336),(8,t165337)])
theorem t128757_ok : checkTreeNode 11 72 11 [1,7,0,3,6,4,0,5,0,2] [] [] t128757 = true := by
  dsimp only [t128757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165334_ok,t165335_ok,t165336_ok,t165337_ok]
  decide +kernel
def t128756 : CertTree := (.conflictDup 4 6 7 9)
theorem t128756_ok : checkTreeNode 11 72 11 [1,6,0,3,10,4,8,5,9,2] [] [] t128756 = true := by
  decide +kernel
def t128755 : CertTree := (.conflictDup 1 3 7 10)
theorem t128755_ok : checkTreeNode 11 72 11 [1,6,10,3,0,4,8,5,9,2] [] [] t128755 = true := by
  decide +kernel
def t128754 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t128754_ok : checkTreeNode 11 72 11 [1,6,0,3,0,4,8,5,9,2] [10] [] t128754 = true := by
  decide +kernel
def t128753 : CertTree := (.conflictDup 4 6 8 10)
theorem t128753_ok : checkTreeNode 11 72 11 [1,6,0,3,8,4,9,5,10,2] [] [] t128753 = true := by
  decide +kernel
def t128752 : CertTree := (.conflictDup 2 4 5 7)
theorem t128752_ok : checkTreeNode 11 72 11 [1,6,10,3,8,4,9,5,0,2] [] [] t128752 = true := by
  decide +kernel
def t128751 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t128751_ok : checkTreeNode 11 72 11 [1,6,0,3,8,4,9,5,0,2] [10] [] t128751 = true := by
  decide +kernel
def t128750 : CertTree := (.branch false t165330 [(1,t165331),(4,t165332),(7,t165333)])
theorem t128750_ok : checkTreeNode 11 72 11 [1,0,7,3,0,4,5,0,6,2] [] [] t128750 = true := by
  dsimp only [t128750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165330_ok,t165331_ok,t165332_ok,t165333_ok]
  decide +kernel
def t128749 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t128749_ok : checkTreeNode 11 72 11 [1,7,0,3,0,4,5,6,10,2] [] [] t128749 = true := by
  decide +kernel
def t128748 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c34518828c2),(833,p 0xa94940a49c524c2c418820c2)] [])
theorem t128748_ok : checkTreeNode 11 72 11 [1,7,0,3,10,4,5,6,0,2] [] [] t128748 = true := by
  decide +kernel
def t128747 : CertTree := (.advance 6 8 t165329)
theorem t128747_ok : checkTreeNode 11 72 11 [1,7,10,3,0,4,5,6,0,2] [] [] t128747 = true := by
  dsimp only [t128747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165329_ok]
  decide +kernel
def t128746 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t128746_ok : checkTreeNode 11 72 11 [1,7,0,3,0,4,5,6,0,2] [10] [] t128746 = true := by
  decide +kernel
def t128745 : CertTree := (.branch false t165325 [(2,t165326),(4,t165327),(7,t165328)])
theorem t128745_ok : checkTreeNode 11 72 11 [1,6,0,3,0,4,5,0,8,2] [] [] t128745 = true := by
  dsimp only [t128745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165325_ok,t165326_ok,t165327_ok,t165328_ok]
  decide +kernel
def t128744 : CertTree := (.branch false t165322 [(2,t165323),(4,t165324)])
theorem t128744_ok : checkTreeNode 11 72 11 [1,6,0,3,0,4,5,8,10,2] [] [] t128744 = true := by
  dsimp only [t128744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165322_ok,t165323_ok,t165324_ok]
  decide +kernel
def t128743 : CertTree := (.conflictDup 3 5 6 8)
theorem t128743_ok : checkTreeNode 11 72 11 [1,6,0,3,10,4,5,8,0,2] [] [] t128743 = true := by
  decide +kernel
def t128742 : CertTree := (.conflictDup 2 4 6 8)
theorem t128742_ok : checkTreeNode 11 72 11 [1,6,10,3,0,4,5,8,0,2] [] [] t128742 = true := by
  decide +kernel
def t128741 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t128741_ok : checkTreeNode 11 72 11 [1,6,0,3,0,4,5,8,0,2] [10] [] t128741 = true := by
  decide +kernel
def t128740 : CertTree := (.conflictDup 4 6 8 10)
theorem t128740_ok : checkTreeNode 11 72 11 [1,6,0,3,8,4,5,0,10,2] [] [] t128740 = true := by
  decide +kernel
def t128739 : CertTree := (.conflictDup 3 6 6 8)
theorem t128739_ok : checkTreeNode 11 72 11 [1,6,0,3,8,4,5,10,0,2] [] [] t128739 = true := by
  decide +kernel
def t128738 : CertTree := (.conflictDup 0 3 4 7)
theorem t128738_ok : checkTreeNode 11 72 11 [1,6,10,3,8,4,5,0,0,2] [] [] t128738 = true := by
  decide +kernel
def t128737 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t128737_ok : checkTreeNode 11 72 11 [1,6,0,3,8,4,5,0,0,2] [10] [] t128737 = true := by
  decide +kernel
def t128736 : CertTree := (.advance 2 4 t165321)
theorem t128736_ok : checkTreeNode 11 72 11 [1,6,8,3,0,4,5,0,10,2] [] [] t128736 = true := by
  dsimp only [t128736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165321_ok]
  decide +kernel
def t128735 : CertTree := (.conflictDup 0 3 6 8)
theorem t128735_ok : checkTreeNode 11 72 11 [1,6,8,3,0,4,5,10,0,2] [] [] t128735 = true := by
  decide +kernel
def t128734 : CertTree := (.conflictDup 1 3 4 6)
theorem t128734_ok : checkTreeNode 11 72 11 [1,6,8,3,10,4,5,0,0,2] [] [] t128734 = true := by
  decide +kernel
def t128733 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t128733_ok : checkTreeNode 11 72 11 [1,6,8,3,0,4,5,0,0,2] [10] [] t128733 = true := by
  decide +kernel
def t128732 : CertTree := (.conflictDup 3 6 8 10)
theorem t128732_ok : checkTreeNode 11 72 11 [1,6,0,3,5,4,0,0,10,2] [] [] t128732 = true := by
  decide +kernel
def t128731 : CertTree := (.branch false t165317 [(2,t165318),(6,t165319),(8,t165320)])
theorem t128731_ok : checkTreeNode 11 72 11 [1,6,0,3,5,4,0,10,0,2] [] [] t128731 = true := by
  dsimp only [t128731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165317_ok,t165318_ok,t165319_ok,t165320_ok]
  decide +kernel
def t128730 : CertTree := (.dual 10005 [(556,p 0x555290714830841442083c618830c2),(2777,p 0x54842018c6)] [])
theorem t128730_ok : checkTreeNode 11 72 11 [1,6,0,3,5,4,10,0,0,2] [] [] t128730 = true := by
  decide +kernel
def t128729 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t128729_ok : checkTreeNode 11 72 11 [1,6,10,3,5,4,0,0,0,2] [] [] t128729 = true := by
  decide +kernel
def t128728 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39439c834618830c2),(858,p 0x5553c739839ca1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t128728_ok : checkTreeNode 11 72 11 [1,6,0,3,5,4,0,0,0,2] [10] [] t128728 = true := by
  decide +kernel
def t128727 : CertTree := (.branch false t165314 [(1,t165315),(4,t165316)])
theorem t128727_ok : checkTreeNode 11 72 11 [1,0,5,3,0,4,10,6,7,2] [] [] t128727 = true := by
  dsimp only [t128727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165314_ok,t165315_ok,t165316_ok]
  decide +kernel
def t128726 : CertTree := (.conflictDup 3 5 7 9)
theorem t128726_ok : checkTreeNode 11 72 11 [1,0,5,3,10,4,0,6,7,2] [] [] t128726 = true := by
  decide +kernel
def t128725 : CertTree := (.conflictDup 1 3 7 10)
theorem t128725_ok : checkTreeNode 11 72 11 [1,10,5,3,0,4,0,6,7,2] [] [] t128725 = true := by
  decide +kernel
def t128724 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128724_ok : checkTreeNode 11 72 11 [1,0,5,3,0,4,0,6,7,2] [10] [] t128724 = true := by
  decide +kernel
def t128723 : CertTree := (.branch false t165310 [(1,t165311),(4,t165312),(7,t165313)])
theorem t128723_ok : checkTreeNode 11 72 11 [1,0,5,3,0,4,6,0,7,2] [] [] t128723 = true := by
  dsimp only [t128723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165310_ok,t165311_ok,t165312_ok,t165313_ok]
  decide +kernel
def t89267 : CertTree := (.conflictDup 5 7 7 10)
theorem t89267_ok : checkTreeNode 11 72 10 [1,0,7,3,0,4,9,5,6,2] [] [] t89267 = true := by
  decide +kernel
def t89266 : CertTree := (.conflictDup 4 6 7 10)
theorem t89266_ok : checkTreeNode 11 72 10 [1,0,7,3,9,4,0,5,6,2] [] [] t89266 = true := by
  decide +kernel
def t89265 : CertTree := (.conflictDup 0 2 2 4)
theorem t89265_ok : checkTreeNode 11 72 10 [1,9,7,3,0,4,0,5,6,2] [] [] t89265 = true := by
  decide +kernel
def t89264 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t89264_ok : checkTreeNode 11 72 10 [1,0,7,3,0,4,0,5,6,2] [9] [] t89264 = true := by
  decide +kernel
def t89263 : CertTree := (.conflictDup 6 8 8 10)
theorem t89263_ok : checkTreeNode 11 72 10 [1,7,0,3,0,4,6,5,9,2] [] [] t89263 = true := by
  decide +kernel
def t89262 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e2c418820c2),(714,p 0x5252)] [])
theorem t89262_ok : checkTreeNode 11 72 10 [1,7,0,3,9,4,6,5,0,2] [] [] t89262 = true := by
  decide +kernel
def t89261 : CertTree := (.advance 5 7 t128758)
theorem t89261_ok : checkTreeNode 11 72 10 [1,7,9,3,0,4,6,5,0,2] [] [] t89261 = true := by
  dsimp only [t89261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128758_ok]
  decide +kernel
def t89260 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t89260_ok : checkTreeNode 11 72 10 [1,7,0,3,0,4,6,5,0,2] [9] [] t89260 = true := by
  decide +kernel
def t89259 : CertTree := (.advance 4 6 t128757)
theorem t89259_ok : checkTreeNode 11 72 10 [1,7,0,3,6,4,0,5,0,2] [] [] t89259 = true := by
  dsimp only [t89259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128757_ok]
  decide +kernel
def t89258 : CertTree := (.conflictDup 5 7 7 9)
theorem t89258_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,9,5,8,2] [] [] t89258 = true := by
  decide +kernel
def t89257 : CertTree := (.conflictDup 4 6 7 9)
theorem t89257_ok : checkTreeNode 11 72 10 [1,6,0,3,9,4,0,5,8,2] [] [] t89257 = true := by
  decide +kernel
def t89256 : CertTree := (.conflictDup 1 3 7 10)
theorem t89256_ok : checkTreeNode 11 72 10 [1,6,9,3,0,4,0,5,8,2] [] [] t89256 = true := by
  decide +kernel
def t89255 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t89255_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,0,5,8,2] [9] [] t89255 = true := by
  decide +kernel
def t89254 : CertTree := (.branch false t128754 [(2,t128755),(4,t128756)])
theorem t89254_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,8,5,9,2] [] [] t89254 = true := by
  dsimp only [t89254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128754_ok,t128755_ok,t128756_ok]
  decide +kernel
def t89253 : CertTree := (.conflictDup 4 6 6 8)
theorem t89253_ok : checkTreeNode 11 72 10 [1,6,0,3,9,4,8,5,0,2] [] [] t89253 = true := by
  decide +kernel
def t89252 : CertTree := (.conflictDup 2 4 5 7)
theorem t89252_ok : checkTreeNode 11 72 10 [1,6,9,3,0,4,8,5,0,2] [] [] t89252 = true := by
  decide +kernel
def t89251 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t89251_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,8,5,0,2] [9] [] t89251 = true := by
  decide +kernel
def t89250 : CertTree := (.conflictDup 3 5 8 10)
theorem t89250_ok : checkTreeNode 11 72 10 [1,6,0,3,8,4,0,5,9,2] [] [] t89250 = true := by
  decide +kernel
def t89249 : CertTree := (.branch false t128751 [(2,t128752),(8,t128753)])
theorem t89249_ok : checkTreeNode 11 72 10 [1,6,0,3,8,4,9,5,0,2] [] [] t89249 = true := by
  dsimp only [t89249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128751_ok,t128752_ok,t128753_ok]
  decide +kernel
def t89248 : CertTree := (.conflictDup 2 4 4 6)
theorem t89248_ok : checkTreeNode 11 72 10 [1,6,9,3,8,4,0,5,0,2] [] [] t89248 = true := by
  decide +kernel
def t89247 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(1667,p 0x5252)] [])
theorem t89247_ok : checkTreeNode 11 72 10 [1,6,0,3,8,4,0,5,0,2] [9] [] t89247 = true := by
  decide +kernel
def t89246 : CertTree := (.conflictDup 2 4 8 10)
theorem t89246_ok : checkTreeNode 11 72 10 [1,6,8,3,0,4,0,5,9,2] [] [] t89246 = true := by
  decide +kernel
def t89245 : CertTree := (.conflictDup 1 3 6 8)
theorem t89245_ok : checkTreeNode 11 72 10 [1,6,8,3,0,4,9,5,0,2] [] [] t89245 = true := by
  decide +kernel
def t89244 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t89244_ok : checkTreeNode 11 72 10 [1,6,8,3,9,4,0,5,0,2] [] [] t89244 = true := by
  decide +kernel
def t89243 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t89243_ok : checkTreeNode 11 72 10 [1,6,8,3,0,4,0,5,0,2] [9] [] t89243 = true := by
  decide +kernel
def t89242 : CertTree := (.advance 2 4 t128750)
theorem t89242_ok : checkTreeNode 11 72 10 [1,0,7,3,0,4,5,0,6,2] [] [] t89242 = true := by
  dsimp only [t89242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128750_ok]
  decide +kernel
def t89241 : CertTree := (.branch false t128746 [(2,t128747),(4,t128748),(8,t128749)])
theorem t89241_ok : checkTreeNode 11 72 10 [1,7,0,3,0,4,5,6,0,2] [] [] t89241 = true := by
  dsimp only [t89241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128746_ok,t128747_ok,t128748_ok,t128749_ok]
  decide +kernel
def t89240 : CertTree := (.advance 8 10 t128745)
theorem t89240_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,5,0,8,2] [] [] t89240 = true := by
  dsimp only [t89240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128745_ok]
  decide +kernel
def t89239 : CertTree := (.branch false t128741 [(2,t128742),(4,t128743),(8,t128744)])
theorem t89239_ok : checkTreeNode 11 72 10 [1,6,0,3,0,4,5,8,0,2] [] [] t89239 = true := by
  dsimp only [t89239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128741_ok,t128742_ok,t128743_ok,t128744_ok]
  decide +kernel
def t89238 : CertTree := (.branch false t128737 [(2,t128738),(7,t128739),(8,t128740)])
theorem t89238_ok : checkTreeNode 11 72 10 [1,6,0,3,8,4,5,0,0,2] [] [] t89238 = true := by
  dsimp only [t89238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128737_ok,t128738_ok,t128739_ok,t128740_ok]
  decide +kernel
def t89237 : CertTree := (.branch false t128733 [(4,t128734),(7,t128735),(8,t128736)])
theorem t89237_ok : checkTreeNode 11 72 10 [1,6,8,3,0,4,5,0,0,2] [] [] t89237 = true := by
  dsimp only [t89237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128733_ok,t128734_ok,t128735_ok,t128736_ok]
  decide +kernel
def t89236 : CertTree := (.branch false t128728 [(2,t128729),(6,t128730),(7,t128731),(8,t128732)])
theorem t89236_ok : checkTreeNode 11 72 10 [1,6,0,3,5,4,0,0,0,2] [] [] t89236 = true := by
  dsimp only [t89236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128728_ok,t128729_ok,t128730_ok,t128731_ok,t128732_ok]
  decide +kernel
def t89235 : CertTree := (.branch false t128724 [(1,t128725),(4,t128726),(6,t128727)])
theorem t89235_ok : checkTreeNode 11 72 10 [1,0,5,3,0,4,0,6,7,2] [] [] t89235 = true := by
  dsimp only [t89235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128724_ok,t128725_ok,t128726_ok,t128727_ok]
  decide +kernel
def t89234 : CertTree := (.conflictDup 5 7 8 10)
theorem t89234_ok : checkTreeNode 11 72 10 [1,0,5,3,0,4,7,6,9,2] [] [] t89234 = true := by
  decide +kernel
def t89233 : CertTree := (.conflictDup 4 6 6 8)
theorem t89233_ok : checkTreeNode 11 72 10 [1,0,5,3,9,4,7,6,0,2] [] [] t89233 = true := by
  decide +kernel
def t89232 : CertTree := (.conflictDup 1 4 5 8)
theorem t89232_ok : checkTreeNode 11 72 10 [1,9,5,3,0,4,7,6,0,2] [] [] t89232 = true := by
  decide +kernel
def t89231 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89231_ok : checkTreeNode 11 72 10 [1,0,5,3,0,4,7,6,0,2] [9] [] t89231 = true := by
  decide +kernel
def t89230 : CertTree := (.advance 5 7 t128723)
theorem t89230_ok : checkTreeNode 11 72 10 [1,0,5,3,0,4,6,0,7,2] [] [] t89230 = true := by
  dsimp only [t89230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128723_ok]
  decide +kernel
def t89229 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t89229_ok : checkTreeNode 11 72 10 [1,0,5,3,0,4,6,7,9,2] [] [] t89229 = true := by
  decide +kernel
def t89228 : CertTree := (.conflictDup 4 6 6 8)
theorem t89228_ok : checkTreeNode 11 72 10 [1,0,5,3,9,4,6,7,0,2] [] [] t89228 = true := by
  decide +kernel
def t89227 : CertTree := (.conflictDup 1 4 5 8)
theorem t89227_ok : checkTreeNode 11 72 10 [1,9,5,3,0,4,6,7,0,2] [] [] t89227 = true := by
  decide +kernel
def t89226 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89226_ok : checkTreeNode 11 72 10 [1,0,5,3,0,4,6,7,0,2] [9] [] t89226 = true := by
  decide +kernel
def t53642 : CertTree := (.branch false t89264 [(1,t89265),(4,t89266),(6,t89267)])
theorem t53642_ok : checkTreeNode 11 72 9 [1,0,7,3,0,4,0,5,6,2] [] [] t53642 = true := by
  dsimp only [t53642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89264_ok,t89265_ok,t89266_ok,t89267_ok]
  decide +kernel
def t53641 : CertTree := (.branch false t89260 [(2,t89261),(4,t89262),(8,t89263)])
theorem t53641_ok : checkTreeNode 11 72 9 [1,7,0,3,0,4,6,5,0,2] [] [] t53641 = true := by
  dsimp only [t53641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89260_ok,t89261_ok,t89262_ok,t89263_ok]
  decide +kernel
def t53640 : CertTree := (.advance 3 5 t89259)
theorem t53640_ok : checkTreeNode 11 72 9 [1,7,0,3,6,4,0,5,0,2] [] [] t53640 = true := by
  dsimp only [t53640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89259_ok]
  decide +kernel
def t53639 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t53639_ok : checkTreeNode 11 72 9 [1,0,6,3,0,4,7,5,8,2] [] [] t53639 = true := by
  decide +kernel
def t53638 : CertTree := (.conflictDup 4 6 6 8)
theorem t53638_ok : checkTreeNode 11 72 9 [1,0,6,3,8,4,7,5,0,2] [] [] t53638 = true := by
  decide +kernel
def t53637 : CertTree := (.conflictDup 0 2 2 4)
theorem t53637_ok : checkTreeNode 11 72 9 [1,8,6,3,0,4,7,5,0,2] [] [] t53637 = true := by
  decide +kernel
def t53636 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53636_ok : checkTreeNode 11 72 9 [1,0,6,3,0,4,7,5,0,2] [8] [] t53636 = true := by
  decide +kernel
def t53635 : CertTree := (.conflictDup 3 5 8 10)
theorem t53635_ok : checkTreeNode 11 72 9 [1,0,6,3,7,4,0,5,8,2] [] [] t53635 = true := by
  decide +kernel
def t53634 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t53634_ok : checkTreeNode 11 72 9 [1,0,6,3,7,4,8,5,0,2] [] [] t53634 = true := by
  decide +kernel
def t53633 : CertTree := (.conflictDup 1 3 3 6)
theorem t53633_ok : checkTreeNode 11 72 9 [1,8,6,3,7,4,0,5,0,2] [] [] t53633 = true := by
  decide +kernel
def t53632 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t53632_ok : checkTreeNode 11 72 9 [1,0,6,3,7,4,0,5,0,2] [8] [] t53632 = true := by
  decide +kernel
def t53631 : CertTree := (.branch false t89255 [(2,t89256),(4,t89257),(6,t89258)])
theorem t53631_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,0,5,8,2] [] [] t53631 = true := by
  dsimp only [t53631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89255_ok,t89256_ok,t89257_ok,t89258_ok]
  decide +kernel
def t53630 : CertTree := (.branch false t89251 [(2,t89252),(4,t89253),(8,t89254)])
theorem t53630_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,8,5,0,2] [] [] t53630 = true := by
  dsimp only [t53630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89251_ok,t89252_ok,t89253_ok,t89254_ok]
  decide +kernel
def t53629 : CertTree := (.branch false t89247 [(2,t89248),(6,t89249),(8,t89250)])
theorem t53629_ok : checkTreeNode 11 72 9 [1,6,0,3,8,4,0,5,0,2] [] [] t53629 = true := by
  dsimp only [t53629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89247_ok,t89248_ok,t89249_ok,t89250_ok]
  decide +kernel
def t53628 : CertTree := (.branch false t89243 [(4,t89244),(6,t89245),(8,t89246)])
theorem t53628_ok : checkTreeNode 11 72 9 [1,6,8,3,0,4,0,5,0,2] [] [] t53628 = true := by
  dsimp only [t53628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89243_ok,t89244_ok,t89245_ok,t89246_ok]
  decide +kernel
def t53627 : CertTree := (.dual 16 [(1,p 0xa94941528e622414834518828c2),(1,p 0xa94941120e61a314824418820c2)] [])
theorem t53627_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,0,5,0,2] [8] [] t53627 = true := by
  decide +kernel
def t53626 : CertTree := (.advance 5 7 t89242)
theorem t53626_ok : checkTreeNode 11 72 9 [1,0,7,3,0,4,5,0,6,2] [] [] t53626 = true := by
  dsimp only [t53626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89242_ok]
  decide +kernel
def t53625 : CertTree := (.conflictDup 2 4 8 10)
theorem t53625_ok : checkTreeNode 11 72 9 [1,0,7,3,0,4,5,6,8,2] [] [] t53625 = true := by
  decide +kernel
def t53624 : CertTree := (.conflictDup 3 5 6 8)
theorem t53624_ok : checkTreeNode 11 72 9 [1,0,7,3,8,4,5,6,0,2] [] [] t53624 = true := by
  decide +kernel
def t53623 : CertTree := (.conflictDup 1 3 5 8)
theorem t53623_ok : checkTreeNode 11 72 9 [1,8,7,3,0,4,5,6,0,2] [] [] t53623 = true := by
  decide +kernel
def t53622 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53622_ok : checkTreeNode 11 72 9 [1,0,7,3,0,4,5,6,0,2] [8] [] t53622 = true := by
  decide +kernel
def t53621 : CertTree := (.advance 5 7 t89241)
theorem t53621_ok : checkTreeNode 11 72 9 [1,7,0,3,0,4,5,6,0,2] [] [] t53621 = true := by
  dsimp only [t53621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89241_ok]
  decide +kernel
def t53620 : CertTree := (.advance 5 7 t89240)
theorem t53620_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,5,0,8,2] [] [] t53620 = true := by
  dsimp only [t53620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89240_ok]
  decide +kernel
def t53619 : CertTree := (.advance 5 7 t89239)
theorem t53619_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,5,8,0,2] [] [] t53619 = true := by
  dsimp only [t53619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89239_ok]
  decide +kernel
def t53618 : CertTree := (.advance 5 7 t89238)
theorem t53618_ok : checkTreeNode 11 72 9 [1,6,0,3,8,4,5,0,0,2] [] [] t53618 = true := by
  dsimp only [t53618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89238_ok]
  decide +kernel
def t53617 : CertTree := (.advance 5 7 t89237)
theorem t53617_ok : checkTreeNode 11 72 9 [1,6,8,3,0,4,5,0,0,2] [] [] t53617 = true := by
  dsimp only [t53617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89237_ok]
  decide +kernel
def t53616 : CertTree := (.dual 7 [(1,p 0xaaa520e21061e39482c418820c2)] [])
theorem t53616_ok : checkTreeNode 11 72 9 [1,6,0,3,0,4,5,0,0,2] [8] [] t53616 = true := by
  decide +kernel
def t53615 : CertTree := (.advance 4 6 t89236)
theorem t53615_ok : checkTreeNode 11 72 9 [1,6,0,3,5,4,0,0,0,2] [] [] t53615 = true := by
  dsimp only [t53615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89236_ok]
  decide +kernel
def t53614 : CertTree := (.advance 8 10 t89235)
theorem t53614_ok : checkTreeNode 11 72 9 [1,0,5,3,0,4,0,6,7,2] [] [] t53614 = true := by
  dsimp only [t53614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89235_ok]
  decide +kernel
def t53613 : CertTree := (.branch false t89231 [(1,t89232),(4,t89233),(8,t89234)])
theorem t53613_ok : checkTreeNode 11 72 9 [1,0,5,3,0,4,7,6,0,2] [] [] t53613 = true := by
  dsimp only [t53613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89231_ok,t89232_ok,t89233_ok,t89234_ok]
  decide +kernel
def t53612 : CertTree := (.advance 8 10 t89230)
theorem t53612_ok : checkTreeNode 11 72 9 [1,0,5,3,0,4,6,0,7,2] [] [] t53612 = true := by
  dsimp only [t53612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89230_ok]
  decide +kernel
def t53611 : CertTree := (.branch false t89226 [(1,t89227),(4,t89228),(8,t89229)])
theorem t53611_ok : checkTreeNode 11 72 9 [1,0,5,3,0,4,6,7,0,2] [] [] t53611 = true := by
  dsimp only [t53611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89226_ok,t89227_ok,t89228_ok,t89229_ok]
  decide +kernel
def t27503 : CertTree := (.conflictDup 5 7 7 9)
theorem t27503_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,7,5,6,2] [] [] t27503 = true := by
  decide +kernel
def t27502 : CertTree := (.conflictDup 4 6 7 9)
theorem t27502_ok : checkTreeNode 11 72 8 [1,0,0,3,7,4,0,5,6,2] [] [] t27502 = true := by
  decide +kernel
def t27501 : CertTree := (.advance 8 10 t53642)
theorem t27501_ok : checkTreeNode 11 72 8 [1,0,7,3,0,4,0,5,6,2] [] [] t27501 = true := by
  dsimp only [t27501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53642_ok]
  decide +kernel
def t27500 : CertTree := (.conflictDup 0 2 8 10)
theorem t27500_ok : checkTreeNode 11 72 8 [1,7,0,3,0,4,0,5,6,2] [] [] t27500 = true := by
  decide +kernel
def t27499 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t27499_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,0,5,6,2] [7] [] t27499 = true := by
  decide +kernel
def t27498 : CertTree := (.dual 9998 [(769,p 0x4472905922082),(769,p 0x3c62904922082),(385,p 0xa1082)] [])
theorem t27498_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,6,5,7,2] [] [] t27498 = true := by
  decide +kernel
def t27497 : CertTree := (.conflictDup 4 6 6 8)
theorem t27497_ok : checkTreeNode 11 72 8 [1,0,0,3,7,4,6,5,0,2] [] [] t27497 = true := by
  decide +kernel
def t27496 : CertTree := (.conflictDup 2 4 5 7)
theorem t27496_ok : checkTreeNode 11 72 8 [1,0,7,3,0,4,6,5,0,2] [] [] t27496 = true := by
  decide +kernel
def t27495 : CertTree := (.advance 0 2 t53641)
theorem t27495_ok : checkTreeNode 11 72 8 [1,7,0,3,0,4,6,5,0,2] [] [] t27495 = true := by
  dsimp only [t27495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53641_ok]
  decide +kernel
def t27494 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t27494_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,6,5,0,2] [7] [] t27494 = true := by
  decide +kernel
def t27493 : CertTree := (.conflictDup 3 5 8 10)
theorem t27493_ok : checkTreeNode 11 72 8 [1,0,0,3,6,4,0,5,7,2] [] [] t27493 = true := by
  decide +kernel
def t27492 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t27492_ok : checkTreeNode 11 72 8 [1,0,0,3,6,4,7,5,0,2] [] [] t27492 = true := by
  decide +kernel
def t27491 : CertTree := (.conflictDup 2 4 4 6)
theorem t27491_ok : checkTreeNode 11 72 8 [1,0,7,3,6,4,0,5,0,2] [] [] t27491 = true := by
  decide +kernel
def t27490 : CertTree := (.advance 0 2 t53640)
theorem t27490_ok : checkTreeNode 11 72 8 [1,7,0,3,6,4,0,5,0,2] [] [] t27490 = true := by
  dsimp only [t27490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53640_ok]
  decide +kernel
def t27489 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t27489_ok : checkTreeNode 11 72 8 [1,0,0,3,6,4,0,5,0,2] [7] [] t27489 = true := by
  decide +kernel
def t27488 : CertTree := (.conflictDup 2 4 8 10)
theorem t27488_ok : checkTreeNode 11 72 8 [1,0,6,3,0,4,0,5,7,2] [] [] t27488 = true := by
  decide +kernel
def t27487 : CertTree := (.branch false t53636 [(1,t53637),(4,t53638),(8,t53639)])
theorem t27487_ok : checkTreeNode 11 72 8 [1,0,6,3,0,4,7,5,0,2] [] [] t27487 = true := by
  dsimp only [t27487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53636_ok,t53637_ok,t53638_ok,t53639_ok]
  decide +kernel
def t27486 : CertTree := (.branch false t53632 [(1,t53633),(6,t53634),(8,t53635)])
theorem t27486_ok : checkTreeNode 11 72 8 [1,0,6,3,7,4,0,5,0,2] [] [] t27486 = true := by
  dsimp only [t27486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53632_ok,t53633_ok,t53634_ok,t53635_ok]
  decide +kernel
def t27485 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t27485_ok : checkTreeNode 11 72 8 [1,7,6,3,0,4,0,5,0,2] [] [] t27485 = true := by
  decide +kernel
def t27484 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27484_ok : checkTreeNode 11 72 8 [1,0,6,3,0,4,0,5,0,2] [7] [] t27484 = true := by
  decide +kernel
def t27483 : CertTree := (.branch false t53627 [(2,t53628),(4,t53629),(6,t53630),(8,t53631)])
theorem t27483_ok : checkTreeNode 11 72 8 [1,6,0,3,0,4,0,5,0,2] [] [] t27483 = true := by
  dsimp only [t27483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53627_ok,t53628_ok,t53629_ok,t53630_ok,t53631_ok]
  decide +kernel
def t27482 : CertTree := (.dual 9998 [(769,p 0x4472905922082),(769,p 0x3c62904922082),(385,p 0xa1082)] [])
theorem t27482_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,5,7,6,2] [] [] t27482 = true := by
  decide +kernel
def t27481 : CertTree := (.dual 20 [(1,p 0x2a520e290614828a41079a3082),(2,p 0x842048a1082),(3,p 0x842038a1082)] [])
theorem t27481_ok : checkTreeNode 11 72 8 [1,0,0,3,7,4,5,0,6,2] [] [] t27481 = true := by
  decide +kernel
def t27480 : CertTree := (.advance 8 10 t53626)
theorem t27480_ok : checkTreeNode 11 72 8 [1,0,7,3,0,4,5,0,6,2] [] [] t27480 = true := by
  dsimp only [t27480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53626_ok]
  decide +kernel
def t27479 : CertTree := (.conflictDup 0 2 8 10)
theorem t27479_ok : checkTreeNode 11 72 8 [1,7,0,3,0,4,5,0,6,2] [] [] t27479 = true := by
  decide +kernel
def t27478 : CertTree := (.dual 10002 [(323,p 0x54a41c520c4472906962882),(107,p 0x54a41c4a0c3c72906962882),(753,p 0x54a41c420c3c62905922082),(215,p 0x521034629048a1082)] [])
theorem t27478_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,5,0,6,2] [7] [] t27478 = true := by
  decide +kernel
def t27477 : CertTree := (.conflictDup 5 7 8 10)
theorem t27477_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,5,6,7,2] [] [] t27477 = true := by
  decide +kernel
def t27476 : CertTree := (.conflictDup 4 6 6 8)
theorem t27476_ok : checkTreeNode 11 72 8 [1,0,0,3,7,4,5,6,0,2] [] [] t27476 = true := by
  decide +kernel
def t27475 : CertTree := (.branch false t53622 [(1,t53623),(4,t53624),(8,t53625)])
theorem t27475_ok : checkTreeNode 11 72 8 [1,0,7,3,0,4,5,6,0,2] [] [] t27475 = true := by
  dsimp only [t27475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53622_ok,t53623_ok,t53624_ok,t53625_ok]
  decide +kernel
def t27474 : CertTree := (.advance 0 2 t53621)
theorem t27474_ok : checkTreeNode 11 72 8 [1,7,0,3,0,4,5,6,0,2] [] [] t27474 = true := by
  dsimp only [t27474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53621_ok]
  decide +kernel
def t27473 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t27473_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,5,6,0,2] [7] [] t27473 = true := by
  decide +kernel
def t27472 : CertTree := (.branch false t53616 [(2,t53617),(4,t53618),(7,t53619),(8,t53620)])
theorem t27472_ok : checkTreeNode 11 72 8 [1,6,0,3,0,4,5,0,0,2] [] [] t27472 = true := by
  dsimp only [t27472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53616_ok,t53617_ok,t53618_ok,t53619_ok,t53620_ok]
  decide +kernel
def t27471 : CertTree := (.conflictDup 4 6 8 10)
theorem t27471_ok : checkTreeNode 11 72 8 [1,0,0,3,5,4,0,6,7,2] [] [] t27471 = true := by
  decide +kernel
def t27470 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t27470_ok : checkTreeNode 11 72 8 [1,0,0,3,5,4,7,6,0,2] [] [] t27470 = true := by
  decide +kernel
def t27469 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27469_ok : checkTreeNode 11 72 8 [1,0,7,3,5,4,0,6,0,2] [] [] t27469 = true := by
  decide +kernel
def t27468 : CertTree := (.conflictDup 0 2 3 5)
theorem t27468_ok : checkTreeNode 11 72 8 [1,7,0,3,5,4,0,6,0,2] [] [] t27468 = true := by
  decide +kernel
def t27467 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t27467_ok : checkTreeNode 11 72 8 [1,0,0,3,5,4,0,6,0,2] [7] [] t27467 = true := by
  decide +kernel
def t27466 : CertTree := (.advance 3 5 t53615)
theorem t27466_ok : checkTreeNode 11 72 8 [1,6,0,3,5,4,0,0,0,2] [] [] t27466 = true := by
  dsimp only [t27466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53615_ok]
  decide +kernel
def t27465 : CertTree := (.advance 2 4 t53614)
theorem t27465_ok : checkTreeNode 11 72 8 [1,0,5,3,0,4,0,6,7,2] [] [] t27465 = true := by
  dsimp only [t27465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53614_ok]
  decide +kernel
def t27464 : CertTree := (.advance 2 4 t53613)
theorem t27464_ok : checkTreeNode 11 72 8 [1,0,5,3,0,4,7,6,0,2] [] [] t27464 = true := by
  dsimp only [t27464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53613_ok]
  decide +kernel
def t27463 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27463_ok : checkTreeNode 11 72 8 [1,0,5,3,7,4,0,6,0,2] [] [] t27463 = true := by
  decide +kernel
def t27462 : CertTree := (.conflictDup 0 2 2 4)
theorem t27462_ok : checkTreeNode 11 72 8 [1,7,5,3,0,4,0,6,0,2] [] [] t27462 = true := by
  decide +kernel
def t27461 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27461_ok : checkTreeNode 11 72 8 [1,0,5,3,0,4,0,6,0,2] [7] [] t27461 = true := by
  decide +kernel
def t27460 : CertTree := (.advance 2 4 t53612)
theorem t27460_ok : checkTreeNode 11 72 8 [1,0,5,3,0,4,6,0,7,2] [] [] t27460 = true := by
  dsimp only [t27460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53612_ok]
  decide +kernel
def t27459 : CertTree := (.advance 2 4 t53611)
theorem t27459_ok : checkTreeNode 11 72 8 [1,0,5,3,0,4,6,7,0,2] [] [] t27459 = true := by
  dsimp only [t27459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53611_ok]
  decide +kernel
def t27458 : CertTree := (.conflictDup 3 5 5 7)
theorem t27458_ok : checkTreeNode 11 72 8 [1,0,5,3,7,4,6,0,0,2] [] [] t27458 = true := by
  decide +kernel
def t27457 : CertTree := (.conflictDup 0 2 2 4)
theorem t27457_ok : checkTreeNode 11 72 8 [1,7,5,3,0,4,6,0,0,2] [] [] t27457 = true := by
  decide +kernel
def t27456 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t27456_ok : checkTreeNode 11 72 8 [1,0,5,3,0,4,6,0,0,2] [7] [] t27456 = true := by
  decide +kernel
def t11348 : CertTree := (.branch false t27499 [(1,t27500),(2,t27501),(4,t27502),(6,t27503)])
theorem t11348_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,5,6,2] [] [] t11348 = true := by
  dsimp only [t11348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27499_ok,t27500_ok,t27501_ok,t27502_ok,t27503_ok]
  decide +kernel
def t11347 : CertTree := (.branch false t27494 [(1,t27495),(2,t27496),(4,t27497),(8,t27498)])
theorem t11347_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,6,5,0,2] [] [] t11347 = true := by
  dsimp only [t11347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27494_ok,t27495_ok,t27496_ok,t27497_ok,t27498_ok]
  decide +kernel
def t11346 : CertTree := (.branch false t27489 [(1,t27490),(2,t27491),(6,t27492),(8,t27493)])
theorem t11346_ok : checkTreeNode 11 72 7 [1,0,0,3,6,4,0,5,0,2] [] [] t11346 = true := by
  dsimp only [t11346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27489_ok,t27490_ok,t27491_ok,t27492_ok,t27493_ok]
  decide +kernel
def t11345 : CertTree := (.branch false t27484 [(1,t27485),(4,t27486),(6,t27487),(8,t27488)])
theorem t11345_ok : checkTreeNode 11 72 7 [1,0,6,3,0,4,0,5,0,2] [] [] t11345 = true := by
  dsimp only [t11345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27484_ok,t27485_ok,t27486_ok,t27487_ok,t27488_ok]
  decide +kernel
def t11344 : CertTree := (.advance 0 2 t27483)
theorem t11344_ok : checkTreeNode 11 72 7 [1,6,0,3,0,4,0,5,0,2] [] [] t11344 = true := by
  dsimp only [t11344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27483_ok]
  decide +kernel
def t11343 : CertTree := (.dual 10003 [(98,p 0x1529282a51cc4472906962882),(1177,p 0x1529282a41cc3c62905922082),(392,p 0x54a4a039ce34629048a1082),(294,p 0xa4a439ce14a50a1082)] [])
theorem t11343_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,5,0,2] [6] [] t11343 = true := by
  decide +kernel
def t11342 : CertTree := (.branch false t27478 [(1,t27479),(2,t27480),(4,t27481),(7,t27482)])
theorem t11342_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,5,0,6,2] [] [] t11342 = true := by
  dsimp only [t11342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27478_ok,t27479_ok,t27480_ok,t27481_ok,t27482_ok]
  decide +kernel
def t11341 : CertTree := (.branch false t27473 [(1,t27474),(2,t27475),(4,t27476),(8,t27477)])
theorem t11341_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,5,6,0,2] [] [] t11341 = true := by
  dsimp only [t11341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27473_ok,t27474_ok,t27475_ok,t27476_ok,t27477_ok]
  decide +kernel
def t11340 : CertTree := (.conflictDup 3 5 5 7)
theorem t11340_ok : checkTreeNode 11 72 7 [1,0,0,3,6,4,5,0,0,2] [] [] t11340 = true := by
  decide +kernel
def t11339 : CertTree := (.conflictDup 2 4 5 7)
theorem t11339_ok : checkTreeNode 11 72 7 [1,0,6,3,0,4,5,0,0,2] [] [] t11339 = true := by
  decide +kernel
def t11338 : CertTree := (.advance 0 2 t27472)
theorem t11338_ok : checkTreeNode 11 72 7 [1,6,0,3,0,4,5,0,0,2] [] [] t11338 = true := by
  dsimp only [t11338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27472_ok]
  decide +kernel
def t11337 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t11337_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,5,0,0,2] [6] [] t11337 = true := by
  decide +kernel
def t11336 : CertTree := (.conflictDup 3 5 8 10)
theorem t11336_ok : checkTreeNode 11 72 7 [1,0,0,3,5,4,0,0,6,2] [] [] t11336 = true := by
  decide +kernel
def t11335 : CertTree := (.branch false t27467 [(1,t27468),(2,t27469),(6,t27470),(8,t27471)])
theorem t11335_ok : checkTreeNode 11 72 7 [1,0,0,3,5,4,0,6,0,2] [] [] t11335 = true := by
  dsimp only [t11335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27467_ok,t27468_ok,t27469_ok,t27470_ok,t27471_ok]
  decide +kernel
def t11334 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11334_ok : checkTreeNode 11 72 7 [1,0,0,3,5,4,6,0,0,2] [] [] t11334 = true := by
  decide +kernel
def t11333 : CertTree := (.conflictDup 2 4 4 6)
theorem t11333_ok : checkTreeNode 11 72 7 [1,0,6,3,5,4,0,0,0,2] [] [] t11333 = true := by
  decide +kernel
def t11332 : CertTree := (.advance 0 2 t27466)
theorem t11332_ok : checkTreeNode 11 72 7 [1,6,0,3,5,4,0,0,0,2] [] [] t11332 = true := by
  dsimp only [t11332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27466_ok]
  decide +kernel
def t11331 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t11331_ok : checkTreeNode 11 72 7 [1,0,0,3,5,4,0,0,0,2] [6] [] t11331 = true := by
  decide +kernel
def t11330 : CertTree := (.conflictDup 2 4 8 10)
theorem t11330_ok : checkTreeNode 11 72 7 [1,0,5,3,0,4,0,0,6,2] [] [] t11330 = true := by
  decide +kernel
def t11329 : CertTree := (.branch false t27461 [(1,t27462),(4,t27463),(6,t27464),(8,t27465)])
theorem t11329_ok : checkTreeNode 11 72 7 [1,0,5,3,0,4,0,6,0,2] [] [] t11329 = true := by
  dsimp only [t11329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27461_ok,t27462_ok,t27463_ok,t27464_ok,t27465_ok]
  decide +kernel
def t11328 : CertTree := (.branch false t27456 [(1,t27457),(4,t27458),(7,t27459),(8,t27460)])
theorem t11328_ok : checkTreeNode 11 72 7 [1,0,5,3,0,4,6,0,0,2] [] [] t11328 = true := by
  dsimp only [t11328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27456_ok,t27457_ok,t27458_ok,t27459_ok,t27460_ok]
  decide +kernel
def t11327 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11327_ok : checkTreeNode 11 72 7 [1,0,5,3,6,4,0,0,0,2] [] [] t11327 = true := by
  decide +kernel
def t11326 : CertTree := (.dual 10000 [(833,p 0x1555120e61a3148),(834,p 0x154d120e61a3148),(833,p 0x154cf1ce61a2948),(833,p 0x5513c7398294a)] [])
theorem t11326_ok : checkTreeNode 11 72 7 [1,6,5,3,0,4,0,0,0,2] [] [] t11326 = true := by
  decide +kernel
def t11325 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t11325_ok : checkTreeNode 11 72 7 [1,0,5,3,0,4,0,0,0,2] [6] [] t11325 = true := by
  decide +kernel
def t3601 : CertTree := (.branch false t11343 [(1,t11344),(2,t11345),(4,t11346),(6,t11347),(8,t11348)])
theorem t3601_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,5,0,2] [] [] t3601 = true := by
  dsimp only [t3601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11343_ok,t11344_ok,t11345_ok,t11346_ok,t11347_ok,t11348_ok]
  decide +kernel
def t3600 : CertTree := (.branch false t11337 [(1,t11338),(2,t11339),(4,t11340),(7,t11341),(8,t11342)])
theorem t3600_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,5,0,0,2] [] [] t3600 = true := by
  dsimp only [t3600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11337_ok,t11338_ok,t11339_ok,t11340_ok,t11341_ok,t11342_ok]
  decide +kernel
def t3599 : CertTree := (.branch false t11331 [(1,t11332),(2,t11333),(6,t11334),(7,t11335),(8,t11336)])
theorem t3599_ok : checkTreeNode 11 72 6 [1,0,0,3,5,4,0,0,0,2] [] [] t3599 = true := by
  dsimp only [t3599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11331_ok,t11332_ok,t11333_ok,t11334_ok,t11335_ok,t11336_ok]
  decide +kernel
def t3598 : CertTree := (.branch false t11325 [(1,t11326),(4,t11327),(6,t11328),(7,t11329),(8,t11330)])
theorem t3598_ok : checkTreeNode 11 72 6 [1,0,5,3,0,4,0,0,0,2] [] [] t3598 = true := by
  dsimp only [t3598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11325_ok,t11326_ok,t11327_ok,t11328_ok,t11329_ok,t11330_ok]
  decide +kernel
end Pure11L72
