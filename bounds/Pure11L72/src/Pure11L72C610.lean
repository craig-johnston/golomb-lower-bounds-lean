import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230308 : CertTree := (.conflictDup 2 5 7 10)
theorem t230308_ok : checkTreeNode 11 72 18 [4,3,13,11,1,9,5,17,6,2] [] [] t230308 = true := by
  decide +kernel
def t230307 : CertTree := (.dual 1 [] [])
theorem t230307_ok : checkTreeNode 11 72 18 [4,3,13,11,1,9,5,0,6,2] [17] [] t230307 = true := by
  decide +kernel
def t229809 : CertTree := (.conflictDup 0 3 6 10)
theorem t229809_ok : checkTreeNode 11 72 17 [4,3,16,8,1,13,6,5,10,2] [] [] t229809 = true := by
  decide +kernel
def t229808 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229808_ok : checkTreeNode 11 72 17 [4,3,0,8,1,13,6,5,10,2] [16] [] t229808 = true := by
  decide +kernel
def t229807 : CertTree := (.branch false t230307 [(7,t230308)])
theorem t229807_ok : checkTreeNode 11 72 17 [4,3,13,11,1,9,5,0,6,2] [] [] t229807 = true := by
  dsimp only [t229807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230307_ok,t230308_ok]
  decide +kernel
def t229806 : CertTree := (.conflictDup 1 3 7 9)
theorem t229806_ok : checkTreeNode 11 72 17 [4,3,16,12,1,5,9,11,8,2] [] [] t229806 = true := by
  decide +kernel
def t229805 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229805_ok : checkTreeNode 11 72 17 [4,3,0,12,1,5,9,11,8,2] [16] [] t229805 = true := by
  decide +kernel
def t228417 : CertTree := (.branch false t229808 [(2,t229809)])
theorem t228417_ok : checkTreeNode 11 72 16 [4,3,0,8,1,13,6,5,10,2] [] [] t228417 = true := by
  dsimp only [t228417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229808_ok,t229809_ok]
  decide +kernel
def t228416 : CertTree := (.advance 1 3 t229807)
theorem t228416_ok : checkTreeNode 11 72 16 [4,3,13,11,1,9,5,0,6,2] [] [] t228416 = true := by
  dsimp only [t228416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229807_ok]
  decide +kernel
def t228415 : CertTree := (.conflictDup 1 4 7 10)
theorem t228415_ok : checkTreeNode 11 72 16 [4,3,6,15,1,11,5,14,8,2] [] [] t228415 = true := by
  decide +kernel
def t228414 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228414_ok : checkTreeNode 11 72 16 [4,3,6,0,1,11,5,14,8,2] [15] [] t228414 = true := by
  decide +kernel
def t228413 : CertTree := (.branch false t229805 [(2,t229806)])
theorem t228413_ok : checkTreeNode 11 72 16 [4,3,0,12,1,5,9,11,8,2] [] [] t228413 = true := by
  dsimp only [t228413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229805_ok,t229806_ok]
  decide +kernel
def t228412 : CertTree := (.conflictDup 2 4 7 10)
theorem t228412_ok : checkTreeNode 11 72 16 [4,3,15,8,1,5,12,10,11,2] [] [] t228412 = true := by
  decide +kernel
def t228411 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228411_ok : checkTreeNode 11 72 16 [4,3,0,8,1,5,12,10,11,2] [15] [] t228411 = true := by
  decide +kernel
def t225692 : CertTree := (.advance 7 9 t228417)
theorem t225692_ok : checkTreeNode 11 72 15 [4,3,0,8,1,13,6,5,10,2] [] [] t225692 = true := by
  dsimp only [t225692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228417_ok]
  decide +kernel
def t225691 : CertTree := (.advance 4 7 t228416)
theorem t225691_ok : checkTreeNode 11 72 15 [4,3,13,11,1,9,5,0,6,2] [] [] t225691 = true := by
  dsimp only [t225691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228416_ok]
  decide +kernel
def t225690 : CertTree := (.branch false t228414 [(3,t228415)])
theorem t225690_ok : checkTreeNode 11 72 15 [4,3,6,0,1,11,5,14,8,2] [] [] t225690 = true := by
  dsimp only [t225690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228414_ok,t228415_ok]
  decide +kernel
def t225689 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t225689_ok : checkTreeNode 11 72 15 [4,3,6,14,1,11,5,0,8,2] [] [] t225689 = true := by
  decide +kernel
def t225688 : CertTree := (.dual 4 [(1,p 0x152107162906)] [])
theorem t225688_ok : checkTreeNode 11 72 15 [4,3,6,0,1,11,5,0,8,2] [14] [] t225688 = true := by
  decide +kernel
def t225687 : CertTree := (.advance 4 7 t228413)
theorem t225687_ok : checkTreeNode 11 72 15 [4,3,0,12,1,5,9,11,8,2] [] [] t225687 = true := by
  dsimp only [t225687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228413_ok]
  decide +kernel
def t225686 : CertTree := (.conflictDup 0 3 7 10)
theorem t225686_ok : checkTreeNode 11 72 15 [4,3,14,9,1,5,12,8,11,2] [] [] t225686 = true := by
  decide +kernel
def t225685 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225685_ok : checkTreeNode 11 72 15 [4,3,0,9,1,5,12,8,11,2] [14] [] t225685 = true := by
  decide +kernel
def t225684 : CertTree := (.branch false t228411 [(2,t228412)])
theorem t225684_ok : checkTreeNode 11 72 15 [4,3,0,8,1,5,12,10,11,2] [] [] t225684 = true := by
  dsimp only [t225684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228411_ok,t228412_ok]
  decide +kernel
def t220066 : CertTree := (.advance 4 6 t225692)
theorem t220066_ok : checkTreeNode 11 72 14 [4,3,0,8,1,13,6,5,10,2] [] [] t220066 = true := by
  dsimp only [t220066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225692_ok]
  decide +kernel
def t220065 : CertTree := (.conflictDup 2 4 6 9)
theorem t220065_ok : checkTreeNode 11 72 14 [4,3,13,8,1,0,6,5,10,2] [] [] t220065 = true := by
  decide +kernel
def t220064 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220064_ok : checkTreeNode 11 72 14 [4,3,0,8,1,0,6,5,10,2] [13] [] t220064 = true := by
  decide +kernel
def t220063 : CertTree := (.conflictDup 3 6 7 10)
theorem t220063_ok : checkTreeNode 11 72 14 [4,3,0,11,1,9,5,13,6,2] [] [] t220063 = true := by
  decide +kernel
def t220062 : CertTree := (.advance 5 7 t225691)
theorem t220062_ok : checkTreeNode 11 72 14 [4,3,13,11,1,9,5,0,6,2] [] [] t220062 = true := by
  dsimp only [t220062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225691_ok]
  decide +kernel
def t220061 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220061_ok : checkTreeNode 11 72 14 [4,3,0,11,1,9,5,0,6,2] [13] [] t220061 = true := by
  decide +kernel
def t220060 : CertTree := (.conflictDup 3 6 7 10)
theorem t220060_ok : checkTreeNode 11 72 14 [4,3,0,9,1,11,5,13,6,2] [] [] t220060 = true := by
  decide +kernel
def t220059 : CertTree := (.conflictDup 1 3 5 7)
theorem t220059_ok : checkTreeNode 11 72 14 [4,3,13,9,1,11,5,0,6,2] [] [] t220059 = true := by
  decide +kernel
def t220058 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220058_ok : checkTreeNode 11 72 14 [4,3,0,9,1,11,5,0,6,2] [13] [] t220058 = true := by
  decide +kernel
def t220057 : CertTree := (.conflictDup 2 4 7 9)
theorem t220057_ok : checkTreeNode 11 72 14 [4,3,9,10,1,0,5,13,6,2] [] [] t220057 = true := by
  decide +kernel
def t220056 : CertTree := (.conflictDup 2 4 4 7)
theorem t220056_ok : checkTreeNode 11 72 14 [4,3,9,10,1,13,5,0,6,2] [] [] t220056 = true := by
  decide +kernel
def t220055 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t220055_ok : checkTreeNode 11 72 14 [4,3,9,10,1,0,5,0,6,2] [13] [] t220055 = true := by
  decide +kernel
def t220054 : CertTree := (.conflictDup 5 7 7 10)
theorem t220054_ok : checkTreeNode 11 72 14 [4,3,0,8,1,13,5,6,10,2] [] [] t220054 = true := by
  decide +kernel
def t220053 : CertTree := (.conflictDup 1 3 7 9)
theorem t220053_ok : checkTreeNode 11 72 14 [4,3,13,8,1,0,5,6,10,2] [] [] t220053 = true := by
  decide +kernel
def t220052 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t220052_ok : checkTreeNode 11 72 14 [4,3,0,8,1,0,5,6,10,2] [13] [] t220052 = true := by
  decide +kernel
def t220051 : CertTree := (.branch false t225688 [(3,t225689),(7,t225690)])
theorem t220051_ok : checkTreeNode 11 72 14 [4,3,6,0,1,11,5,0,8,2] [] [] t220051 = true := by
  dsimp only [t220051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225688_ok,t225689_ok,t225690_ok]
  decide +kernel
def t220050 : CertTree := (.advance 5 7 t225687)
theorem t220050_ok : checkTreeNode 11 72 14 [4,3,0,12,1,5,9,11,8,2] [] [] t220050 = true := by
  dsimp only [t220050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225687_ok]
  decide +kernel
def t220049 : CertTree := (.conflictDup 4 7 7 9)
theorem t220049_ok : checkTreeNode 11 72 14 [4,3,9,0,1,5,13,11,8,2] [] [] t220049 = true := by
  decide +kernel
def t220048 : CertTree := (.conflictDup 3 6 7 9)
theorem t220048_ok : checkTreeNode 11 72 14 [4,3,9,13,1,5,0,11,8,2] [] [] t220048 = true := by
  decide +kernel
def t220047 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t220047_ok : checkTreeNode 11 72 14 [4,3,9,0,1,5,0,11,8,2] [13] [] t220047 = true := by
  decide +kernel
def t220046 : CertTree := (.branch false t225685 [(2,t225686)])
theorem t220046_ok : checkTreeNode 11 72 14 [4,3,0,9,1,5,12,8,11,2] [] [] t220046 = true := by
  dsimp only [t220046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225685_ok,t225686_ok]
  decide +kernel
def t220045 : CertTree := (.advance 3 6 t225684)
theorem t220045_ok : checkTreeNode 11 72 14 [4,3,0,8,1,5,12,10,11,2] [] [] t220045 = true := by
  dsimp only [t220045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225684_ok]
  decide +kernel
def t220044 : CertTree := (.conflictDup 4 7 7 9)
theorem t220044_ok : checkTreeNode 11 72 14 [4,3,8,0,1,5,13,9,10,2] [] [] t220044 = true := by
  decide +kernel
def t220043 : CertTree := (.conflictDup 2 4 7 10)
theorem t220043_ok : checkTreeNode 11 72 14 [4,3,8,13,1,5,0,9,10,2] [] [] t220043 = true := by
  decide +kernel
def t220042 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t220042_ok : checkTreeNode 11 72 14 [4,3,8,0,1,5,0,9,10,2] [13] [] t220042 = true := by
  decide +kernel
def t207240 : CertTree := (.branch false t220064 [(2,t220065),(5,t220066)])
theorem t207240_ok : checkTreeNode 11 72 13 [4,3,0,8,1,0,6,5,10,2] [] [] t207240 = true := by
  dsimp only [t207240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220064_ok,t220065_ok,t220066_ok]
  decide +kernel
def t207239 : CertTree := (.conflictDup 5 7 7 10)
theorem t207239_ok : checkTreeNode 11 72 13 [4,3,0,10,1,12,5,9,6,2] [] [] t207239 = true := by
  decide +kernel
def t207238 : CertTree := (.conflictDup 1 3 7 9)
theorem t207238_ok : checkTreeNode 11 72 13 [4,3,12,10,1,0,5,9,6,2] [] [] t207238 = true := by
  decide +kernel
def t207237 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t207237_ok : checkTreeNode 11 72 13 [4,3,0,10,1,0,5,9,6,2] [12] [] t207237 = true := by
  decide +kernel
def t207236 : CertTree := (.conflictDup 3 6 6 9)
theorem t207236_ok : checkTreeNode 11 72 13 [4,3,0,12,1,9,5,11,6,2] [] [] t207236 = true := by
  decide +kernel
def t207235 : CertTree := (.conflictDup 0 3 7 10)
theorem t207235_ok : checkTreeNode 11 72 13 [4,3,12,0,1,9,5,11,6,2] [] [] t207235 = true := by
  decide +kernel
def t207234 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t207234_ok : checkTreeNode 11 72 13 [4,3,0,0,1,9,5,11,6,2] [12] [] t207234 = true := by
  decide +kernel
def t207233 : CertTree := (.branch false t220061 [(2,t220062),(7,t220063)])
theorem t207233_ok : checkTreeNode 11 72 13 [4,3,0,11,1,9,5,0,6,2] [] [] t207233 = true := by
  dsimp only [t207233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220061_ok,t220062_ok,t220063_ok]
  decide +kernel
def t207232 : CertTree := (.conflictDup 5 7 7 9)
theorem t207232_ok : checkTreeNode 11 72 13 [4,3,0,9,1,12,5,11,6,2] [] [] t207232 = true := by
  decide +kernel
def t207231 : CertTree := (.conflictDup 0 3 7 10)
theorem t207231_ok : checkTreeNode 11 72 13 [4,3,12,9,1,0,5,11,6,2] [] [] t207231 = true := by
  decide +kernel
def t207230 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t207230_ok : checkTreeNode 11 72 13 [4,3,0,9,1,0,5,11,6,2] [12] [] t207230 = true := by
  decide +kernel
def t207229 : CertTree := (.branch false t220058 [(2,t220059),(7,t220060)])
theorem t207229_ok : checkTreeNode 11 72 13 [4,3,0,9,1,11,5,0,6,2] [] [] t207229 = true := by
  dsimp only [t207229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220058_ok,t220059_ok,t220060_ok]
  decide +kernel
def t207228 : CertTree := (.conflictDup 2 4 7 10)
theorem t207228_ok : checkTreeNode 11 72 13 [4,3,11,9,1,0,5,12,6,2] [] [] t207228 = true := by
  decide +kernel
def t207227 : CertTree := (.conflictDup 0 3 4 7)
theorem t207227_ok : checkTreeNode 11 72 13 [4,3,11,9,1,12,5,0,6,2] [] [] t207227 = true := by
  decide +kernel
def t207226 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207226_ok : checkTreeNode 11 72 13 [4,3,11,9,1,0,5,0,6,2] [12] [] t207226 = true := by
  decide +kernel
def t207225 : CertTree := (.branch false t220055 [(5,t220056),(7,t220057)])
theorem t207225_ok : checkTreeNode 11 72 13 [4,3,9,10,1,0,5,0,6,2] [] [] t207225 = true := by
  dsimp only [t207225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220055_ok,t220056_ok,t220057_ok]
  decide +kernel
def t207224 : CertTree := (.branch false t220052 [(2,t220053),(5,t220054)])
theorem t207224_ok : checkTreeNode 11 72 13 [4,3,0,8,1,0,5,6,10,2] [] [] t207224 = true := by
  dsimp only [t207224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220052_ok,t220053_ok,t220054_ok]
  decide +kernel
def t207223 : CertTree := (.conflictDup 0 3 4 6)
theorem t207223_ok : checkTreeNode 11 72 13 [4,3,6,0,1,12,5,11,8,2] [] [] t207223 = true := by
  decide +kernel
def t207222 : CertTree := (.conflictDup 1 4 7 10)
theorem t207222_ok : checkTreeNode 11 72 13 [4,3,6,12,1,0,5,11,8,2] [] [] t207222 = true := by
  decide +kernel
def t207221 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t207221_ok : checkTreeNode 11 72 13 [4,3,6,0,1,0,5,11,8,2] [12] [] t207221 = true := by
  decide +kernel
def t207220 : CertTree := (.advance 0 3 t220051)
theorem t207220_ok : checkTreeNode 11 72 13 [4,3,6,0,1,11,5,0,8,2] [] [] t207220 = true := by
  dsimp only [t207220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220051_ok]
  decide +kernel
def t207219 : CertTree := (.conflictDup 5 7 7 9)
theorem t207219_ok : checkTreeNode 11 72 13 [4,3,11,0,1,5,12,9,8,2] [] [] t207219 = true := by
  decide +kernel
def t207218 : CertTree := (.conflictDup 0 3 3 6)
theorem t207218_ok : checkTreeNode 11 72 13 [4,3,11,12,1,5,0,9,8,2] [] [] t207218 = true := by
  decide +kernel
def t207217 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t207217_ok : checkTreeNode 11 72 13 [4,3,11,0,1,5,0,9,8,2] [12] [] t207217 = true := by
  decide +kernel
def t207216 : CertTree := (.advance 3 5 t220050)
theorem t207216_ok : checkTreeNode 11 72 13 [4,3,0,12,1,5,9,11,8,2] [] [] t207216 = true := by
  dsimp only [t207216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220050_ok]
  decide +kernel
def t207215 : CertTree := (.conflictDup 0 3 7 9)
theorem t207215_ok : checkTreeNode 11 72 13 [4,3,12,0,1,5,9,11,8,2] [] [] t207215 = true := by
  decide +kernel
def t207214 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t207214_ok : checkTreeNode 11 72 13 [4,3,0,0,1,5,9,11,8,2] [12] [] t207214 = true := by
  decide +kernel
def t207213 : CertTree := (.branch false t220047 [(3,t220048),(6,t220049)])
theorem t207213_ok : checkTreeNode 11 72 13 [4,3,9,0,1,5,0,11,8,2] [] [] t207213 = true := by
  dsimp only [t207213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220047_ok,t220048_ok,t220049_ok]
  decide +kernel
def t207212 : CertTree := (.conflictDup 3 6 6 8)
theorem t207212_ok : checkTreeNode 11 72 13 [4,3,0,12,1,5,10,8,9,2] [] [] t207212 = true := by
  decide +kernel
def t207211 : CertTree := (.conflictDup 0 3 7 10)
theorem t207211_ok : checkTreeNode 11 72 13 [4,3,12,0,1,5,10,8,9,2] [] [] t207211 = true := by
  decide +kernel
def t207210 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t207210_ok : checkTreeNode 11 72 13 [4,3,0,0,1,5,10,8,9,2] [12] [] t207210 = true := by
  decide +kernel
def t207209 : CertTree := (.advance 8 10 t220046)
theorem t207209_ok : checkTreeNode 11 72 13 [4,3,0,9,1,5,12,8,11,2] [] [] t207209 = true := by
  dsimp only [t207209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220046_ok]
  decide +kernel
def t207208 : CertTree := (.conflictDup 2 4 7 10)
theorem t207208_ok : checkTreeNode 11 72 13 [4,3,12,9,1,5,0,8,11,2] [] [] t207208 = true := by
  decide +kernel
def t207207 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t207207_ok : checkTreeNode 11 72 13 [4,3,0,9,1,5,0,8,11,2] [12] [] t207207 = true := by
  decide +kernel
def t207206 : CertTree := (.conflictDup 3 6 6 8)
theorem t207206_ok : checkTreeNode 11 72 13 [4,3,0,12,1,5,8,10,9,2] [] [] t207206 = true := by
  decide +kernel
def t207205 : CertTree := (.conflictDup 0 3 7 9)
theorem t207205_ok : checkTreeNode 11 72 13 [4,3,12,0,1,5,8,10,9,2] [] [] t207205 = true := by
  decide +kernel
def t207204 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t207204_ok : checkTreeNode 11 72 13 [4,3,0,0,1,5,8,10,9,2] [12] [] t207204 = true := by
  decide +kernel
def t207203 : CertTree := (.advance 8 10 t220045)
theorem t207203_ok : checkTreeNode 11 72 13 [4,3,0,8,1,5,12,10,11,2] [] [] t207203 = true := by
  dsimp only [t207203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220045_ok]
  decide +kernel
def t207202 : CertTree := (.conflictDup 1 4 7 10)
theorem t207202_ok : checkTreeNode 11 72 13 [4,3,12,8,1,5,0,10,11,2] [] [] t207202 = true := by
  decide +kernel
def t207201 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t207201_ok : checkTreeNode 11 72 13 [4,3,0,8,1,5,0,10,11,2] [12] [] t207201 = true := by
  decide +kernel
def t207200 : CertTree := (.branch false t220042 [(3,t220043),(6,t220044)])
theorem t207200_ok : checkTreeNode 11 72 13 [4,3,8,0,1,5,0,9,10,2] [] [] t207200 = true := by
  dsimp only [t207200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220042_ok,t220043_ok,t220044_ok]
  decide +kernel
def t182747 : CertTree := (.advance 8 10 t207240)
theorem t182747_ok : checkTreeNode 11 72 12 [4,3,0,8,1,0,6,5,10,2] [] [] t182747 = true := by
  dsimp only [t182747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207240_ok]
  decide +kernel
def t182746 : CertTree := (.branch false t207237 [(2,t207238),(5,t207239)])
theorem t182746_ok : checkTreeNode 11 72 12 [4,3,0,10,1,0,5,9,6,2] [] [] t182746 = true := by
  dsimp only [t182746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207237_ok,t207238_ok,t207239_ok]
  decide +kernel
def t182745 : CertTree := (.branch false t207234 [(2,t207235),(3,t207236)])
theorem t182745_ok : checkTreeNode 11 72 12 [4,3,0,0,1,9,5,11,6,2] [] [] t182745 = true := by
  dsimp only [t182745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207234_ok,t207235_ok,t207236_ok]
  decide +kernel
def t182744 : CertTree := (.advance 3 5 t207233)
theorem t182744_ok : checkTreeNode 11 72 12 [4,3,0,11,1,9,5,0,6,2] [] [] t182744 = true := by
  dsimp only [t182744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207233_ok]
  decide +kernel
def t182743 : CertTree := (.conflictDup 1 3 5 7)
theorem t182743_ok : checkTreeNode 11 72 12 [4,3,11,0,1,9,5,0,6,2] [] [] t182743 = true := by
  decide +kernel
def t182742 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182742_ok : checkTreeNode 11 72 12 [4,3,0,0,1,9,5,0,6,2] [11] [] t182742 = true := by
  decide +kernel
def t182741 : CertTree := (.branch false t207230 [(2,t207231),(5,t207232)])
theorem t182741_ok : checkTreeNode 11 72 12 [4,3,0,9,1,0,5,11,6,2] [] [] t182741 = true := by
  dsimp only [t182741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207230_ok,t207231_ok,t207232_ok]
  decide +kernel
def t182740 : CertTree := (.advance 4 6 t207229)
theorem t182740_ok : checkTreeNode 11 72 12 [4,3,0,9,1,11,5,0,6,2] [] [] t182740 = true := by
  dsimp only [t182740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207229_ok]
  decide +kernel
def t182739 : CertTree := (.branch false t207226 [(5,t207227),(7,t207228)])
theorem t182739_ok : checkTreeNode 11 72 12 [4,3,11,9,1,0,5,0,6,2] [] [] t182739 = true := by
  dsimp only [t182739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207226_ok,t207227_ok,t207228_ok]
  decide +kernel
def t182738 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182738_ok : checkTreeNode 11 72 12 [4,3,0,9,1,0,5,0,6,2] [11] [] t182738 = true := by
  decide +kernel
def t182737 : CertTree := (.advance 1 3 t207225)
theorem t182737_ok : checkTreeNode 11 72 12 [4,3,9,10,1,0,5,0,6,2] [] [] t182737 = true := by
  dsimp only [t182737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207225_ok]
  decide +kernel
def t182736 : CertTree := (.advance 8 10 t207224)
theorem t182736_ok : checkTreeNode 11 72 12 [4,3,0,8,1,0,5,6,10,2] [] [] t182736 = true := by
  dsimp only [t182736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207224_ok]
  decide +kernel
def t182735 : CertTree := (.branch false t207221 [(3,t207222),(5,t207223)])
theorem t182735_ok : checkTreeNode 11 72 12 [4,3,6,0,1,0,5,11,8,2] [] [] t182735 = true := by
  dsimp only [t182735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207221_ok,t207222_ok,t207223_ok]
  decide +kernel
def t182734 : CertTree := (.advance 4 6 t207220)
theorem t182734_ok : checkTreeNode 11 72 12 [4,3,6,0,1,11,5,0,8,2] [] [] t182734 = true := by
  dsimp only [t182734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207220_ok]
  decide +kernel
def t182733 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t182733_ok : checkTreeNode 11 72 12 [4,3,6,11,1,0,5,0,8,2] [] [] t182733 = true := by
  decide +kernel
def t182732 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t182732_ok : checkTreeNode 11 72 12 [4,3,6,0,1,0,5,0,8,2] [11] [] t182732 = true := by
  decide +kernel
def t182731 : CertTree := (.conflictDup 4 7 7 9)
theorem t182731_ok : checkTreeNode 11 72 12 [4,3,0,0,1,5,11,9,8,2] [] [] t182731 = true := by
  decide +kernel
def t182730 : CertTree := (.conflictDup 3 6 7 9)
theorem t182730_ok : checkTreeNode 11 72 12 [4,3,0,11,1,5,0,9,8,2] [] [] t182730 = true := by
  decide +kernel
def t182729 : CertTree := (.branch false t207217 [(3,t207218),(6,t207219)])
theorem t182729_ok : checkTreeNode 11 72 12 [4,3,11,0,1,5,0,9,8,2] [] [] t182729 = true := by
  dsimp only [t182729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207217_ok,t207218_ok,t207219_ok]
  decide +kernel
def t182728 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t182728_ok : checkTreeNode 11 72 12 [4,3,0,0,1,5,0,9,8,2] [11] [] t182728 = true := by
  decide +kernel
def t182727 : CertTree := (.branch false t207214 [(2,t207215),(3,t207216)])
theorem t182727_ok : checkTreeNode 11 72 12 [4,3,0,0,1,5,9,11,8,2] [] [] t182727 = true := by
  dsimp only [t182727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207214_ok,t207215_ok,t207216_ok]
  decide +kernel
def t182726 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t182726_ok : checkTreeNode 11 72 12 [4,3,0,11,1,5,9,0,8,2] [] [] t182726 = true := by
  decide +kernel
def t182725 : CertTree := (.conflictDup 1 3 5 7)
theorem t182725_ok : checkTreeNode 11 72 12 [4,3,11,0,1,5,9,0,8,2] [] [] t182725 = true := by
  decide +kernel
def t182724 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182724_ok : checkTreeNode 11 72 12 [4,3,0,0,1,5,9,0,8,2] [11] [] t182724 = true := by
  decide +kernel
def t182723 : CertTree := (.advance 1 3 t207213)
theorem t182723_ok : checkTreeNode 11 72 12 [4,3,9,0,1,5,0,11,8,2] [] [] t182723 = true := by
  dsimp only [t182723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207213_ok]
  decide +kernel
def t182722 : CertTree := (.conflictDup 0 3 5 7)
theorem t182722_ok : checkTreeNode 11 72 12 [4,3,9,0,1,5,11,0,8,2] [] [] t182722 = true := by
  decide +kernel
def t182721 : CertTree := (.conflictDup 1 3 3 5)
theorem t182721_ok : checkTreeNode 11 72 12 [4,3,9,11,1,5,0,0,8,2] [] [] t182721 = true := by
  decide +kernel
def t182720 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t182720_ok : checkTreeNode 11 72 12 [4,3,9,0,1,5,0,0,8,2] [11] [] t182720 = true := by
  decide +kernel
def t182719 : CertTree := (.branch false t207210 [(2,t207211),(3,t207212)])
theorem t182719_ok : checkTreeNode 11 72 12 [4,3,0,0,1,5,10,8,9,2] [] [] t182719 = true := by
  dsimp only [t182719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207210_ok,t207211_ok,t207212_ok]
  decide +kernel
def t182718 : CertTree := (.conflictDup 3 5 8 10)
theorem t182718_ok : checkTreeNode 11 72 12 [4,3,0,11,1,5,9,8,10,2] [] [] t182718 = true := by
  decide +kernel
def t182717 : CertTree := (.conflictDup 0 3 7 9)
theorem t182717_ok : checkTreeNode 11 72 12 [4,3,11,0,1,5,9,8,10,2] [] [] t182717 = true := by
  decide +kernel
def t182716 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182716_ok : checkTreeNode 11 72 12 [4,3,0,0,1,5,9,8,10,2] [11] [] t182716 = true := by
  decide +kernel
def t182715 : CertTree := (.branch false t207207 [(2,t207208),(6,t207209)])
theorem t182715_ok : checkTreeNode 11 72 12 [4,3,0,9,1,5,0,8,11,2] [] [] t182715 = true := by
  dsimp only [t182715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207207_ok,t207208_ok,t207209_ok]
  decide +kernel
def t182714 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t182714_ok : checkTreeNode 11 72 12 [4,3,0,9,1,5,11,8,0,2] [] [] t182714 = true := by
  decide +kernel
def t182713 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t182713_ok : checkTreeNode 11 72 12 [4,3,11,9,1,5,0,8,0,2] [] [] t182713 = true := by
  decide +kernel
def t182712 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t182712_ok : checkTreeNode 11 72 12 [4,3,0,9,1,5,0,8,0,2] [11] [] t182712 = true := by
  decide +kernel
def t182711 : CertTree := (.branch false t207204 [(2,t207205),(3,t207206)])
theorem t182711_ok : checkTreeNode 11 72 12 [4,3,0,0,1,5,8,10,9,2] [] [] t182711 = true := by
  dsimp only [t182711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207204_ok,t207205_ok,t207206_ok]
  decide +kernel
def t182710 : CertTree := (.conflictDup 3 5 8 10)
theorem t182710_ok : checkTreeNode 11 72 12 [4,3,0,11,1,5,8,9,10,2] [] [] t182710 = true := by
  decide +kernel
def t182709 : CertTree := (.conflictDup 1 3 4 7)
theorem t182709_ok : checkTreeNode 11 72 12 [4,3,11,0,1,5,8,9,10,2] [] [] t182709 = true := by
  decide +kernel
def t182708 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182708_ok : checkTreeNode 11 72 12 [4,3,0,0,1,5,8,9,10,2] [11] [] t182708 = true := by
  decide +kernel
def t182707 : CertTree := (.branch false t207201 [(2,t207202),(6,t207203)])
theorem t182707_ok : checkTreeNode 11 72 12 [4,3,0,8,1,5,0,10,11,2] [] [] t182707 = true := by
  dsimp only [t182707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207201_ok,t207202_ok,t207203_ok]
  decide +kernel
def t182706 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t182706_ok : checkTreeNode 11 72 12 [4,3,0,8,1,5,11,10,0,2] [] [] t182706 = true := by
  decide +kernel
def t182705 : CertTree := (.conflictDup 1 3 3 6)
theorem t182705_ok : checkTreeNode 11 72 12 [4,3,11,8,1,5,0,10,0,2] [] [] t182705 = true := by
  decide +kernel
def t182704 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t182704_ok : checkTreeNode 11 72 12 [4,3,0,8,1,5,0,10,0,2] [11] [] t182704 = true := by
  decide +kernel
def t182703 : CertTree := (.advance 8 10 t207200)
theorem t182703_ok : checkTreeNode 11 72 12 [4,3,8,0,1,5,0,9,10,2] [] [] t182703 = true := by
  dsimp only [t182703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207200_ok]
  decide +kernel
def t149760 : CertTree := (.advance 6 8 t182747)
theorem t149760_ok : checkTreeNode 11 72 11 [4,3,0,8,1,0,6,5,10,2] [] [] t149760 = true := by
  dsimp only [t149760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182747_ok]
  decide +kernel
def t149759 : CertTree := (.conflictDup 4 6 6 8)
theorem t149759_ok : checkTreeNode 11 72 11 [4,3,0,8,1,10,6,5,0,2] [] [] t149759 = true := by
  decide +kernel
def t149758 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t149758_ok : checkTreeNode 11 72 11 [4,3,10,8,1,0,6,5,0,2] [] [] t149758 = true := by
  decide +kernel
def t149757 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149757_ok : checkTreeNode 11 72 11 [4,3,0,8,1,0,6,5,0,2] [10] [] t149757 = true := by
  decide +kernel
def t149756 : CertTree := (.conflictDup 5 7 7 9)
theorem t149756_ok : checkTreeNode 11 72 11 [4,3,0,0,1,10,5,9,6,2] [] [] t149756 = true := by
  decide +kernel
def t149755 : CertTree := (.advance 3 5 t182746)
theorem t149755_ok : checkTreeNode 11 72 11 [4,3,0,10,1,0,5,9,6,2] [] [] t149755 = true := by
  dsimp only [t149755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182746_ok]
  decide +kernel
def t149754 : CertTree := (.conflictDup 0 3 7 10)
theorem t149754_ok : checkTreeNode 11 72 11 [4,3,10,0,1,0,5,9,6,2] [] [] t149754 = true := by
  decide +kernel
def t149753 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149753_ok : checkTreeNode 11 72 11 [4,3,0,0,1,0,5,9,6,2] [10] [] t149753 = true := by
  decide +kernel
def t149752 : CertTree := (.branch false t182742 [(2,t182743),(3,t182744),(7,t182745)])
theorem t149752_ok : checkTreeNode 11 72 11 [4,3,0,0,1,9,5,0,6,2] [] [] t149752 = true := by
  dsimp only [t149752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182742_ok,t182743_ok,t182744_ok,t182745_ok]
  decide +kernel
def t149751 : CertTree := (.branch false t182738 [(2,t182739),(5,t182740),(7,t182741)])
theorem t149751_ok : checkTreeNode 11 72 11 [4,3,0,9,1,0,5,0,6,2] [] [] t149751 = true := by
  dsimp only [t149751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182738_ok,t182739_ok,t182740_ok,t182741_ok]
  decide +kernel
def t149750 : CertTree := (.conflictDup 0 3 7 9)
theorem t149750_ok : checkTreeNode 11 72 11 [4,3,9,0,1,0,5,10,6,2] [] [] t149750 = true := by
  decide +kernel
def t149749 : CertTree := (.conflictDup 0 3 4 7)
theorem t149749_ok : checkTreeNode 11 72 11 [4,3,9,0,1,10,5,0,6,2] [] [] t149749 = true := by
  decide +kernel
def t149748 : CertTree := (.advance 3 5 t182737)
theorem t149748_ok : checkTreeNode 11 72 11 [4,3,9,10,1,0,5,0,6,2] [] [] t149748 = true := by
  dsimp only [t149748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182737_ok]
  decide +kernel
def t149747 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t149747_ok : checkTreeNode 11 72 11 [4,3,9,0,1,0,5,0,6,2] [10] [] t149747 = true := by
  decide +kernel
def t149746 : CertTree := (.advance 6 8 t182736)
theorem t149746_ok : checkTreeNode 11 72 11 [4,3,0,8,1,0,5,6,10,2] [] [] t149746 = true := by
  dsimp only [t149746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182736_ok]
  decide +kernel
def t149745 : CertTree := (.conflictDup 4 6 6 8)
theorem t149745_ok : checkTreeNode 11 72 11 [4,3,0,8,1,10,5,6,0,2] [] [] t149745 = true := by
  decide +kernel
def t149744 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t149744_ok : checkTreeNode 11 72 11 [4,3,10,8,1,0,5,6,0,2] [] [] t149744 = true := by
  decide +kernel
def t149743 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149743_ok : checkTreeNode 11 72 11 [4,3,0,8,1,0,5,6,0,2] [10] [] t149743 = true := by
  decide +kernel
def t149742 : CertTree := (.branch false t182732 [(3,t182733),(5,t182734),(7,t182735)])
theorem t149742_ok : checkTreeNode 11 72 11 [4,3,6,0,1,0,5,0,8,2] [] [] t149742 = true := by
  dsimp only [t149742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182732_ok,t182733_ok,t182734_ok,t182735_ok]
  decide +kernel
def t149741 : CertTree := (.branch false t182728 [(2,t182729),(3,t182730),(6,t182731)])
theorem t149741_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,0,9,8,2] [] [] t149741 = true := by
  dsimp only [t149741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182728_ok,t182729_ok,t182730_ok,t182731_ok]
  decide +kernel
def t149740 : CertTree := (.branch false t182724 [(2,t182725),(3,t182726),(7,t182727)])
theorem t149740_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,9,0,8,2] [] [] t149740 = true := by
  dsimp only [t149740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182724_ok,t182725_ok,t182726_ok,t182727_ok]
  decide +kernel
def t149739 : CertTree := (.branch false t182720 [(3,t182721),(6,t182722),(7,t182723)])
theorem t149739_ok : checkTreeNode 11 72 11 [4,3,9,0,1,5,0,0,8,2] [] [] t149739 = true := by
  dsimp only [t149739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182720_ok,t182721_ok,t182722_ok,t182723_ok]
  decide +kernel
def t149738 : CertTree := (.advance 8 10 t182719)
theorem t149738_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,10,8,9,2] [] [] t149738 = true := by
  dsimp only [t149738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182719_ok]
  decide +kernel
def t149737 : CertTree := (.conflictDup 3 5 8 10)
theorem t149737_ok : checkTreeNode 11 72 11 [4,3,0,10,1,5,0,8,9,2] [] [] t149737 = true := by
  decide +kernel
def t149736 : CertTree := (.conflictDup 0 3 7 9)
theorem t149736_ok : checkTreeNode 11 72 11 [4,3,10,0,1,5,0,8,9,2] [] [] t149736 = true := by
  decide +kernel
def t149735 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t149735_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,0,8,9,2] [10] [] t149735 = true := by
  decide +kernel
def t149734 : CertTree := (.branch false t182716 [(2,t182717),(3,t182718)])
theorem t149734_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,9,8,10,2] [] [] t149734 = true := by
  dsimp only [t149734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182716_ok,t182717_ok,t182718_ok]
  decide +kernel
def t149733 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(2308,p 0x4a52)] [])
theorem t149733_ok : checkTreeNode 11 72 11 [4,3,0,10,1,5,9,8,0,2] [] [] t149733 = true := by
  decide +kernel
def t149732 : CertTree := (.conflictDup 0 3 6 8)
theorem t149732_ok : checkTreeNode 11 72 11 [4,3,10,0,1,5,9,8,0,2] [] [] t149732 = true := by
  decide +kernel
def t149731 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t149731_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,9,8,0,2] [10] [] t149731 = true := by
  decide +kernel
def t149730 : CertTree := (.branch false t182712 [(2,t182713),(6,t182714),(8,t182715)])
theorem t149730_ok : checkTreeNode 11 72 11 [4,3,0,9,1,5,0,8,0,2] [] [] t149730 = true := by
  dsimp only [t149730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182712_ok,t182713_ok,t182714_ok,t182715_ok]
  decide +kernel
def t149729 : CertTree := (.conflictDup 1 3 8 10)
theorem t149729_ok : checkTreeNode 11 72 11 [4,3,9,0,1,5,0,8,10,2] [] [] t149729 = true := by
  decide +kernel
def t149728 : CertTree := (.conflictDup 0 3 4 7)
theorem t149728_ok : checkTreeNode 11 72 11 [4,3,9,0,1,5,10,8,0,2] [] [] t149728 = true := by
  decide +kernel
def t149727 : CertTree := (.conflictDup 0 3 3 6)
theorem t149727_ok : checkTreeNode 11 72 11 [4,3,9,10,1,5,0,8,0,2] [] [] t149727 = true := by
  decide +kernel
def t149726 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t149726_ok : checkTreeNode 11 72 11 [4,3,9,0,1,5,0,8,0,2] [10] [] t149726 = true := by
  decide +kernel
def t149725 : CertTree := (.advance 8 10 t182711)
theorem t149725_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,8,10,9,2] [] [] t149725 = true := by
  dsimp only [t149725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182711_ok]
  decide +kernel
def t149724 : CertTree := (.conflictDup 3 5 8 10)
theorem t149724_ok : checkTreeNode 11 72 11 [4,3,0,10,1,5,8,0,9,2] [] [] t149724 = true := by
  decide +kernel
def t149723 : CertTree := (.conflictDup 1 3 5 7)
theorem t149723_ok : checkTreeNode 11 72 11 [4,3,10,0,1,5,8,0,9,2] [] [] t149723 = true := by
  decide +kernel
def t149722 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t149722_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,8,0,9,2] [10] [] t149722 = true := by
  decide +kernel
def t149721 : CertTree := (.branch false t182708 [(2,t182709),(3,t182710)])
theorem t149721_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,8,9,10,2] [] [] t149721 = true := by
  dsimp only [t149721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182708_ok,t182709_ok,t182710_ok]
  decide +kernel
def t149720 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(2308,p 0x4a52)] [])
theorem t149720_ok : checkTreeNode 11 72 11 [4,3,0,10,1,5,8,9,0,2] [] [] t149720 = true := by
  decide +kernel
def t149719 : CertTree := (.conflictDup 0 3 6 8)
theorem t149719_ok : checkTreeNode 11 72 11 [4,3,10,0,1,5,8,9,0,2] [] [] t149719 = true := by
  decide +kernel
def t149718 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t149718_ok : checkTreeNode 11 72 11 [4,3,0,0,1,5,8,9,0,2] [10] [] t149718 = true := by
  decide +kernel
def t149717 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t149717_ok : checkTreeNode 11 72 11 [4,3,0,8,1,5,0,0,10,2] [] [] t149717 = true := by
  decide +kernel
def t149716 : CertTree := (.branch false t182704 [(2,t182705),(6,t182706),(8,t182707)])
theorem t149716_ok : checkTreeNode 11 72 11 [4,3,0,8,1,5,0,10,0,2] [] [] t149716 = true := by
  dsimp only [t149716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182704_ok,t182705_ok,t182706_ok,t182707_ok]
  decide +kernel
def t149715 : CertTree := (.dual 15 [(1,p 0x555290714830a41442083c718838c2)] [])
theorem t149715_ok : checkTreeNode 11 72 11 [4,3,0,8,1,5,10,0,0,2] [] [] t149715 = true := by
  decide +kernel
def t149714 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t149714_ok : checkTreeNode 11 72 11 [4,3,10,8,1,5,0,0,0,2] [] [] t149714 = true := by
  decide +kernel
def t149713 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t149713_ok : checkTreeNode 11 72 11 [4,3,0,8,1,5,0,0,0,2] [10] [] t149713 = true := by
  decide +kernel
def t149712 : CertTree := (.advance 1 3 t182703)
theorem t149712_ok : checkTreeNode 11 72 11 [4,3,8,0,1,5,0,9,10,2] [] [] t149712 = true := by
  dsimp only [t149712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182703_ok]
  decide +kernel
def t149711 : CertTree := (.conflictDup 0 3 5 7)
theorem t149711_ok : checkTreeNode 11 72 11 [4,3,8,0,1,5,10,9,0,2] [] [] t149711 = true := by
  decide +kernel
def t149710 : CertTree := (.conflictDup 1 3 3 5)
theorem t149710_ok : checkTreeNode 11 72 11 [4,3,8,10,1,5,0,9,0,2] [] [] t149710 = true := by
  decide +kernel
def t149709 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t149709_ok : checkTreeNode 11 72 11 [4,3,8,0,1,5,0,9,0,2] [10] [] t149709 = true := by
  decide +kernel
def t110539 : CertTree := (.conflictDup 4 6 8 10)
theorem t110539_ok : checkTreeNode 11 72 10 [4,3,0,0,1,9,6,5,8,2] [] [] t110539 = true := by
  decide +kernel
def t110538 : CertTree := (.conflictDup 3 5 8 10)
theorem t110538_ok : checkTreeNode 11 72 10 [4,3,0,9,1,0,6,5,8,2] [] [] t110538 = true := by
  decide +kernel
def t110537 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t110537_ok : checkTreeNode 11 72 10 [4,3,9,0,1,0,6,5,8,2] [] [] t110537 = true := by
  decide +kernel
def t110536 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110536_ok : checkTreeNode 11 72 10 [4,3,0,0,1,0,6,5,8,2] [9] [] t110536 = true := by
  decide +kernel
def t110535 : CertTree := (.branch false t149757 [(2,t149758),(5,t149759),(8,t149760)])
theorem t110535_ok : checkTreeNode 11 72 10 [4,3,0,8,1,0,6,5,0,2] [] [] t110535 = true := by
  dsimp only [t110535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149757_ok,t149758_ok,t149759_ok,t149760_ok]
  decide +kernel
def t110534 : CertTree := (.branch false t149753 [(2,t149754),(3,t149755),(5,t149756)])
theorem t110534_ok : checkTreeNode 11 72 10 [4,3,0,0,1,0,5,9,6,2] [] [] t110534 = true := by
  dsimp only [t110534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149753_ok,t149754_ok,t149755_ok,t149756_ok]
  decide +kernel
def t110533 : CertTree := (.advance 4 6 t149752)
theorem t110533_ok : checkTreeNode 11 72 10 [4,3,0,0,1,9,5,0,6,2] [] [] t110533 = true := by
  dsimp only [t110533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149752_ok]
  decide +kernel
def t110532 : CertTree := (.advance 3 5 t149751)
theorem t110532_ok : checkTreeNode 11 72 10 [4,3,0,9,1,0,5,0,6,2] [] [] t110532 = true := by
  dsimp only [t110532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149751_ok]
  decide +kernel
def t110531 : CertTree := (.branch false t149747 [(3,t149748),(5,t149749),(7,t149750)])
theorem t110531_ok : checkTreeNode 11 72 10 [4,3,9,0,1,0,5,0,6,2] [] [] t110531 = true := by
  dsimp only [t110531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149747_ok,t149748_ok,t149749_ok,t149750_ok]
  decide +kernel
def t110530 : CertTree := (.dual 10002 [(1429,p 0x54a41c78e628d2c318818c2),(1428,p 0x421034631458e18c4)] [])
theorem t110530_ok : checkTreeNode 11 72 10 [4,3,0,0,1,0,5,0,6,2] [9] [] t110530 = true := by
  decide +kernel
def t110529 : CertTree := (.conflictDup 4 6 8 10)
theorem t110529_ok : checkTreeNode 11 72 10 [4,3,0,0,1,9,5,6,8,2] [] [] t110529 = true := by
  decide +kernel
def t110528 : CertTree := (.conflictDup 3 5 8 10)
theorem t110528_ok : checkTreeNode 11 72 10 [4,3,0,9,1,0,5,6,8,2] [] [] t110528 = true := by
  decide +kernel
def t110527 : CertTree := (.conflictDup 0 3 7 10)
theorem t110527_ok : checkTreeNode 11 72 10 [4,3,9,0,1,0,5,6,8,2] [] [] t110527 = true := by
  decide +kernel
def t110526 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110526_ok : checkTreeNode 11 72 10 [4,3,0,0,1,0,5,6,8,2] [9] [] t110526 = true := by
  decide +kernel
def t110525 : CertTree := (.branch false t149743 [(2,t149744),(5,t149745),(8,t149746)])
theorem t110525_ok : checkTreeNode 11 72 10 [4,3,0,8,1,0,5,6,0,2] [] [] t110525 = true := by
  dsimp only [t110525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149743_ok,t149744_ok,t149745_ok,t149746_ok]
  decide +kernel
def t110524 : CertTree := (.advance 8 10 t149742)
theorem t110524_ok : checkTreeNode 11 72 10 [4,3,6,0,1,0,5,0,8,2] [] [] t110524 = true := by
  dsimp only [t110524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149742_ok]
  decide +kernel
def t110523 : CertTree := (.advance 8 10 t149741)
theorem t110523_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,0,9,8,2] [] [] t110523 = true := by
  dsimp only [t110523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149741_ok]
  decide +kernel
def t110522 : CertTree := (.advance 8 10 t149740)
theorem t110522_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,9,0,8,2] [] [] t110522 = true := by
  dsimp only [t110522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149740_ok]
  decide +kernel
def t110521 : CertTree := (.conflictDup 3 5 8 10)
theorem t110521_ok : checkTreeNode 11 72 10 [4,3,0,9,1,5,0,0,8,2] [] [] t110521 = true := by
  decide +kernel
def t110520 : CertTree := (.advance 8 10 t149739)
theorem t110520_ok : checkTreeNode 11 72 10 [4,3,9,0,1,5,0,0,8,2] [] [] t110520 = true := by
  dsimp only [t110520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149739_ok]
  decide +kernel
def t110519 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t110519_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,0,0,8,2] [9] [] t110519 = true := by
  decide +kernel
def t110518 : CertTree := (.branch false t149735 [(2,t149736),(3,t149737),(6,t149738)])
theorem t110518_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,0,8,9,2] [] [] t110518 = true := by
  dsimp only [t110518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149735_ok,t149736_ok,t149737_ok,t149738_ok]
  decide +kernel
def t110517 : CertTree := (.branch false t149731 [(2,t149732),(3,t149733),(8,t149734)])
theorem t110517_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,9,8,0,2] [] [] t110517 = true := by
  dsimp only [t110517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149731_ok,t149732_ok,t149733_ok,t149734_ok]
  decide +kernel
def t110516 : CertTree := (.advance 3 5 t149730)
theorem t110516_ok : checkTreeNode 11 72 10 [4,3,0,9,1,5,0,8,0,2] [] [] t110516 = true := by
  dsimp only [t110516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149730_ok]
  decide +kernel
def t110515 : CertTree := (.branch false t149726 [(3,t149727),(6,t149728),(8,t149729)])
theorem t110515_ok : checkTreeNode 11 72 10 [4,3,9,0,1,5,0,8,0,2] [] [] t110515 = true := by
  dsimp only [t110515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149726_ok,t149727_ok,t149728_ok,t149729_ok]
  decide +kernel
def t110514 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t110514_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,0,8,0,2] [9] [] t110514 = true := by
  decide +kernel
def t110513 : CertTree := (.branch false t149722 [(2,t149723),(3,t149724),(7,t149725)])
theorem t110513_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,8,0,9,2] [] [] t110513 = true := by
  dsimp only [t110513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149722_ok,t149723_ok,t149724_ok,t149725_ok]
  decide +kernel
def t110512 : CertTree := (.branch false t149718 [(2,t149719),(3,t149720),(8,t149721)])
theorem t110512_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,8,9,0,2] [] [] t110512 = true := by
  dsimp only [t110512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149718_ok,t149719_ok,t149720_ok,t149721_ok]
  decide +kernel
def t110511 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(3333,p 0x4a52)] [])
theorem t110511_ok : checkTreeNode 11 72 10 [4,3,0,9,1,5,8,0,0,2] [] [] t110511 = true := by
  decide +kernel
def t110510 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t110510_ok : checkTreeNode 11 72 10 [4,3,9,0,1,5,8,0,0,2] [] [] t110510 = true := by
  decide +kernel
def t110509 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t110509_ok : checkTreeNode 11 72 10 [4,3,0,0,1,5,8,0,0,2] [9] [] t110509 = true := by
  decide +kernel
def t110508 : CertTree := (.branch false t149713 [(2,t149714),(6,t149715),(7,t149716),(8,t149717)])
theorem t110508_ok : checkTreeNode 11 72 10 [4,3,0,8,1,5,0,0,0,2] [] [] t110508 = true := by
  dsimp only [t110508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149713_ok,t149714_ok,t149715_ok,t149716_ok,t149717_ok]
  decide +kernel
def t110507 : CertTree := (.conflictDup 1 3 8 10)
theorem t110507_ok : checkTreeNode 11 72 10 [4,3,8,0,1,5,0,0,9,2] [] [] t110507 = true := by
  decide +kernel
def t110506 : CertTree := (.branch false t149709 [(3,t149710),(6,t149711),(8,t149712)])
theorem t110506_ok : checkTreeNode 11 72 10 [4,3,8,0,1,5,0,9,0,2] [] [] t110506 = true := by
  dsimp only [t110506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149709_ok,t149710_ok,t149711_ok,t149712_ok]
  decide +kernel
def t110505 : CertTree := (.conflictDup 0 3 4 7)
theorem t110505_ok : checkTreeNode 11 72 10 [4,3,8,0,1,5,9,0,0,2] [] [] t110505 = true := by
  decide +kernel
def t110504 : CertTree := (.conflictDup 0 3 3 6)
theorem t110504_ok : checkTreeNode 11 72 10 [4,3,8,9,1,5,0,0,0,2] [] [] t110504 = true := by
  decide +kernel
def t110503 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t110503_ok : checkTreeNode 11 72 10 [4,3,8,0,1,5,0,0,0,2] [9] [] t110503 = true := by
  decide +kernel
def t70806 : CertTree := (.branch false t110536 [(2,t110537),(3,t110538),(5,t110539)])
theorem t70806_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,6,5,8,2] [] [] t70806 = true := by
  dsimp only [t70806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110536_ok,t110537_ok,t110538_ok,t110539_ok]
  decide +kernel
def t70805 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t70805_ok : checkTreeNode 11 72 9 [4,3,0,0,1,8,6,5,0,2] [] [] t70805 = true := by
  decide +kernel
def t70804 : CertTree := (.advance 3 5 t110535)
theorem t70804_ok : checkTreeNode 11 72 9 [4,3,0,8,1,0,6,5,0,2] [] [] t70804 = true := by
  dsimp only [t70804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110535_ok]
  decide +kernel
def t70803 : CertTree := (.conflictDup 1 3 6 8)
theorem t70803_ok : checkTreeNode 11 72 9 [4,3,8,0,1,0,6,5,0,2] [] [] t70803 = true := by
  decide +kernel
def t70802 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t70802_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,6,5,0,2] [8] [] t70802 = true := by
  decide +kernel
def t70801 : CertTree := (.conflictDup 0 3 7 9)
theorem t70801_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,0,5,8,2] [] [] t70801 = true := by
  decide +kernel
def t70800 : CertTree := (.conflictDup 0 3 6 8)
theorem t70800_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,8,5,0,2] [] [] t70800 = true := by
  decide +kernel
def t70799 : CertTree := (.conflictDup 1 3 4 6)
theorem t70799_ok : checkTreeNode 11 72 9 [4,3,6,0,1,8,0,5,0,2] [] [] t70799 = true := by
  decide +kernel
def t70798 : CertTree := (.conflictDup 1 3 3 5)
theorem t70798_ok : checkTreeNode 11 72 9 [4,3,6,8,1,0,0,5,0,2] [] [] t70798 = true := by
  decide +kernel
def t70797 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t70797_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,0,5,0,2] [8] [] t70797 = true := by
  decide +kernel
def t70796 : CertTree := (.branch false t110530 [(2,t110531),(3,t110532),(5,t110533),(7,t110534)])
theorem t70796_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,5,0,6,2] [] [] t70796 = true := by
  dsimp only [t70796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110530_ok,t110531_ok,t110532_ok,t110533_ok,t110534_ok]
  decide +kernel
def t70795 : CertTree := (.branch false t110526 [(2,t110527),(3,t110528),(5,t110529)])
theorem t70795_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,5,6,8,2] [] [] t70795 = true := by
  dsimp only [t70795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110526_ok,t110527_ok,t110528_ok,t110529_ok]
  decide +kernel
def t70794 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t70794_ok : checkTreeNode 11 72 9 [4,3,0,0,1,8,5,6,0,2] [] [] t70794 = true := by
  decide +kernel
def t70793 : CertTree := (.advance 3 5 t110525)
theorem t70793_ok : checkTreeNode 11 72 9 [4,3,0,8,1,0,5,6,0,2] [] [] t70793 = true := by
  dsimp only [t70793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110525_ok]
  decide +kernel
def t70792 : CertTree := (.conflictDup 1 3 6 8)
theorem t70792_ok : checkTreeNode 11 72 9 [4,3,8,0,1,0,5,6,0,2] [] [] t70792 = true := by
  decide +kernel
def t70791 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t70791_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,5,6,0,2] [8] [] t70791 = true := by
  decide +kernel
def t70790 : CertTree := (.advance 1 3 t110524)
theorem t70790_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,5,0,8,2] [] [] t70790 = true := by
  dsimp only [t70790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110524_ok]
  decide +kernel
def t70789 : CertTree := (.conflictDup 0 3 6 8)
theorem t70789_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,5,8,0,2] [] [] t70789 = true := by
  decide +kernel
def t70788 : CertTree := (.conflictDup 0 3 5 7)
theorem t70788_ok : checkTreeNode 11 72 9 [4,3,6,0,1,8,5,0,0,2] [] [] t70788 = true := by
  decide +kernel
def t70787 : CertTree := (.conflictDup 1 3 3 5)
theorem t70787_ok : checkTreeNode 11 72 9 [4,3,6,8,1,0,5,0,0,2] [] [] t70787 = true := by
  decide +kernel
def t70786 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t70786_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,5,0,0,2] [8] [] t70786 = true := by
  decide +kernel
def t70785 : CertTree := (.branch false t110519 [(2,t110520),(3,t110521),(6,t110522),(7,t110523)])
theorem t70785_ok : checkTreeNode 11 72 9 [4,3,0,0,1,5,0,0,8,2] [] [] t70785 = true := by
  dsimp only [t70785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110519_ok,t110520_ok,t110521_ok,t110522_ok,t110523_ok]
  decide +kernel
def t70784 : CertTree := (.branch false t110514 [(2,t110515),(3,t110516),(6,t110517),(8,t110518)])
theorem t70784_ok : checkTreeNode 11 72 9 [4,3,0,0,1,5,0,8,0,2] [] [] t70784 = true := by
  dsimp only [t70784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110514_ok,t110515_ok,t110516_ok,t110517_ok,t110518_ok]
  decide +kernel
def t70783 : CertTree := (.branch false t110509 [(2,t110510),(3,t110511),(7,t110512),(8,t110513)])
theorem t70783_ok : checkTreeNode 11 72 9 [4,3,0,0,1,5,8,0,0,2] [] [] t70783 = true := by
  dsimp only [t70783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110509_ok,t110510_ok,t110511_ok,t110512_ok,t110513_ok]
  decide +kernel
def t70782 : CertTree := (.advance 3 5 t110508)
theorem t70782_ok : checkTreeNode 11 72 9 [4,3,0,8,1,5,0,0,0,2] [] [] t70782 = true := by
  dsimp only [t70782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110508_ok]
  decide +kernel
def t70781 : CertTree := (.branch false t110503 [(3,t110504),(6,t110505),(7,t110506),(8,t110507)])
theorem t70781_ok : checkTreeNode 11 72 9 [4,3,8,0,1,5,0,0,0,2] [] [] t70781 = true := by
  dsimp only [t70781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110503_ok,t110504_ok,t110505_ok,t110506_ok,t110507_ok]
  decide +kernel
def t70780 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t70780_ok : checkTreeNode 11 72 9 [4,3,0,0,1,5,0,0,0,2] [8] [] t70780 = true := by
  decide +kernel
def t38826 : CertTree := (.branch false t70802 [(2,t70803),(3,t70804),(5,t70805),(8,t70806)])
theorem t38826_ok : checkTreeNode 11 72 8 [4,3,0,0,1,0,6,5,0,2] [] [] t38826 = true := by
  dsimp only [t38826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70802_ok,t70803_ok,t70804_ok,t70805_ok,t70806_ok]
  decide +kernel
def t38825 : CertTree := (.branch false t70797 [(3,t70798),(5,t70799),(6,t70800),(8,t70801)])
theorem t38825_ok : checkTreeNode 11 72 8 [4,3,6,0,1,0,0,5,0,2] [] [] t38825 = true := by
  dsimp only [t38825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70797_ok,t70798_ok,t70799_ok,t70800_ok,t70801_ok]
  decide +kernel
def t38824 : CertTree := (.advance 8 10 t70796)
theorem t38824_ok : checkTreeNode 11 72 8 [4,3,0,0,1,0,5,0,6,2] [] [] t38824 = true := by
  dsimp only [t38824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70796_ok]
  decide +kernel
def t38823 : CertTree := (.branch false t70791 [(2,t70792),(3,t70793),(5,t70794),(8,t70795)])
theorem t38823_ok : checkTreeNode 11 72 8 [4,3,0,0,1,0,5,6,0,2] [] [] t38823 = true := by
  dsimp only [t38823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70791_ok,t70792_ok,t70793_ok,t70794_ok,t70795_ok]
  decide +kernel
def t38822 : CertTree := (.branch false t70786 [(3,t70787),(5,t70788),(7,t70789),(8,t70790)])
theorem t38822_ok : checkTreeNode 11 72 8 [4,3,6,0,1,0,5,0,0,2] [] [] t38822 = true := by
  dsimp only [t38822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70786_ok,t70787_ok,t70788_ok,t70789_ok,t70790_ok]
  decide +kernel
def t38821 : CertTree := (.branch false t70780 [(2,t70781),(3,t70782),(6,t70783),(7,t70784),(8,t70785)])
theorem t38821_ok : checkTreeNode 11 72 8 [4,3,0,0,1,5,0,0,0,2] [] [] t38821 = true := by
  dsimp only [t38821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70780_ok,t70781_ok,t70782_ok,t70783_ok,t70784_ok,t70785_ok]
  decide +kernel
def t18642 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t18642_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,0,5,6,2] [] [] t18642 = true := by
  decide +kernel
def t18641 : CertTree := (.advance 0 2 t38826)
theorem t18641_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,6,5,0,2] [] [] t18641 = true := by
  dsimp only [t18641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38826_ok]
  decide +kernel
def t18640 : CertTree := (.conflictDup 0 2 4 6)
theorem t18640_ok : checkTreeNode 11 72 7 [4,3,0,0,1,6,0,5,0,2] [] [] t18640 = true := by
  decide +kernel
def t18639 : CertTree := (.conflictDup 0 2 3 5)
theorem t18639_ok : checkTreeNode 11 72 7 [4,3,0,6,1,0,0,5,0,2] [] [] t18639 = true := by
  decide +kernel
def t18638 : CertTree := (.advance 0 2 t38825)
theorem t18638_ok : checkTreeNode 11 72 7 [4,3,6,0,1,0,0,5,0,2] [] [] t18638 = true := by
  dsimp only [t18638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38825_ok]
  decide +kernel
def t18637 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18637_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,0,5,0,2] [6] [] t18637 = true := by
  decide +kernel
def t18636 : CertTree := (.advance 0 2 t38824)
theorem t18636_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,5,0,6,2] [] [] t18636 = true := by
  dsimp only [t18636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38824_ok]
  decide +kernel
def t18635 : CertTree := (.advance 0 2 t38823)
theorem t18635_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,5,6,0,2] [] [] t18635 = true := by
  dsimp only [t18635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38823_ok]
  decide +kernel
def t18634 : CertTree := (.conflictDup 0 2 4 6)
theorem t18634_ok : checkTreeNode 11 72 7 [4,3,0,0,1,6,5,0,0,2] [] [] t18634 = true := by
  decide +kernel
def t18633 : CertTree := (.conflictDup 0 2 3 5)
theorem t18633_ok : checkTreeNode 11 72 7 [4,3,0,6,1,0,5,0,0,2] [] [] t18633 = true := by
  decide +kernel
def t18632 : CertTree := (.advance 0 2 t38822)
theorem t18632_ok : checkTreeNode 11 72 7 [4,3,6,0,1,0,5,0,0,2] [] [] t18632 = true := by
  dsimp only [t18632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38822_ok]
  decide +kernel
def t18631 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18631_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,5,0,0,2] [6] [] t18631 = true := by
  decide +kernel
def t18630 : CertTree := (.advance 0 2 t38821)
theorem t18630_ok : checkTreeNode 11 72 7 [4,3,0,0,1,5,0,0,0,2] [] [] t18630 = true := by
  dsimp only [t18630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38821_ok]
  decide +kernel
def t6948 : CertTree := (.dual 10002 [(1429,p 0xa94a4954cf1cc50a520528c2944),(714,p 0x2a52924cf3463142948),(1428,p 0x1529492279a318a),(715,p 0x54a52439ce)] [])
theorem t6948_ok : checkTreeNode 11 72 7 [1,2,6,4,0,0,0,0,5,0] [] [] t6948 = true := by
  decide +kernel
def t6947 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t6947_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,0,5,0] [6] [] t6947 = true := by
  decide +kernel
def t6784 : CertTree := (.conflictDup 0 2 8 10)
theorem t6784_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,0,5,2] [] [] t6784 = true := by
  decide +kernel
def t6783 : CertTree := (.branch false t18637 [(2,t18638),(3,t18639),(5,t18640),(6,t18641),(8,t18642)])
theorem t6783_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,0,5,0,2] [] [] t6783 = true := by
  dsimp only [t6783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18637_ok,t18638_ok,t18639_ok,t18640_ok,t18641_ok,t18642_ok]
  decide +kernel
def t6782 : CertTree := (.branch false t18631 [(2,t18632),(3,t18633),(5,t18634),(7,t18635),(8,t18636)])
theorem t6782_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,5,0,0,2] [] [] t6782 = true := by
  dsimp only [t6782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18631_ok,t18632_ok,t18633_ok,t18634_ok,t18635_ok,t18636_ok]
  decide +kernel
def t6781 : CertTree := (.advance 4 6 t18630)
theorem t6781_ok : checkTreeNode 11 72 6 [4,3,0,0,1,5,0,0,0,2] [] [] t6781 = true := by
  dsimp only [t6781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18630_ok]
  decide +kernel
end Pure11L72
