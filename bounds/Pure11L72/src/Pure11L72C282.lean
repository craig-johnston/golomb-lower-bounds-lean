import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218250 : CertTree := (.conflictDup 1 4 7 9)
theorem t218250_ok : checkTreeNode 11 72 14 [2,10,6,1,0,3,8,13,4,5] [] [] t218250 = true := by
  decide +kernel
def t218249 : CertTree := (.conflictDup 1 3 4 6)
theorem t218249_ok : checkTreeNode 11 72 14 [2,10,6,1,13,3,8,0,4,5] [] [] t218249 = true := by
  decide +kernel
def t218248 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218248_ok : checkTreeNode 11 72 14 [2,10,6,1,0,3,8,0,4,5] [13] [] t218248 = true := by
  decide +kernel
def t218247 : CertTree := (.conflictDup 3 7 7 10)
theorem t218247_ok : checkTreeNode 11 72 14 [2,6,0,1,11,3,7,13,4,5] [] [] t218247 = true := by
  decide +kernel
def t218246 : CertTree := (.conflictDup 0 3 4 7)
theorem t218246_ok : checkTreeNode 11 72 14 [2,6,13,1,11,3,7,0,4,5] [] [] t218246 = true := by
  decide +kernel
def t218245 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218245_ok : checkTreeNode 11 72 14 [2,6,0,1,11,3,7,0,4,5] [13] [] t218245 = true := by
  decide +kernel
def t218244 : CertTree := (.conflictDup 1 3 7 9)
theorem t218244_ok : checkTreeNode 11 72 14 [2,6,11,1,0,3,7,13,4,5] [] [] t218244 = true := by
  decide +kernel
def t218243 : CertTree := (.conflictDup 1 3 3 6)
theorem t218243_ok : checkTreeNode 11 72 14 [2,6,11,1,13,3,7,0,4,5] [] [] t218243 = true := by
  decide +kernel
def t218242 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218242_ok : checkTreeNode 11 72 14 [2,6,11,1,0,3,7,0,4,5] [13] [] t218242 = true := by
  decide +kernel
def t204052 : CertTree := (.branch false t218248 [(4,t218249),(7,t218250)])
theorem t204052_ok : checkTreeNode 11 72 13 [2,10,6,1,0,3,8,0,4,5] [] [] t204052 = true := by
  dsimp only [t204052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218248_ok,t218249_ok,t218250_ok]
  decide +kernel
def t204051 : CertTree := (.conflictDup 3 6 7 10)
theorem t204051_ok : checkTreeNode 11 72 13 [2,6,0,1,12,3,10,7,4,5] [] [] t204051 = true := by
  decide +kernel
def t204050 : CertTree := (.conflictDup 0 4 6 9)
theorem t204050_ok : checkTreeNode 11 72 13 [2,6,12,1,0,3,10,7,4,5] [] [] t204050 = true := by
  decide +kernel
def t204049 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204049_ok : checkTreeNode 11 72 13 [2,6,0,1,0,3,10,7,4,5] [12] [] t204049 = true := by
  decide +kernel
def t204048 : CertTree := (.conflictDup 4 6 7 9)
theorem t204048_ok : checkTreeNode 11 72 13 [2,6,0,1,12,3,7,11,4,5] [] [] t204048 = true := by
  decide +kernel
def t204047 : CertTree := (.conflictDup 0 3 7 10)
theorem t204047_ok : checkTreeNode 11 72 13 [2,6,12,1,0,3,7,11,4,5] [] [] t204047 = true := by
  decide +kernel
def t204046 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204046_ok : checkTreeNode 11 72 13 [2,6,0,1,0,3,7,11,4,5] [12] [] t204046 = true := by
  decide +kernel
def t204045 : CertTree := (.branch false t218245 [(2,t218246),(7,t218247)])
theorem t204045_ok : checkTreeNode 11 72 13 [2,6,0,1,11,3,7,0,4,5] [] [] t204045 = true := by
  dsimp only [t204045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218245_ok,t218246_ok,t218247_ok]
  decide +kernel
def t204044 : CertTree := (.branch false t218242 [(4,t218243),(7,t218244)])
theorem t204044_ok : checkTreeNode 11 72 13 [2,6,11,1,0,3,7,0,4,5] [] [] t204044 = true := by
  dsimp only [t204044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218242_ok,t218243_ok,t218244_ok]
  decide +kernel
def t178416 : CertTree := (.advance 0 2 t204052)
theorem t178416_ok : checkTreeNode 11 72 12 [2,10,6,1,0,3,8,0,4,5] [] [] t178416 = true := by
  dsimp only [t178416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204052_ok]
  decide +kernel
def t178415 : CertTree := (.branch false t204049 [(2,t204050),(4,t204051)])
theorem t178415_ok : checkTreeNode 11 72 12 [2,6,0,1,0,3,10,7,4,5] [] [] t178415 = true := by
  dsimp only [t178415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204049_ok,t204050_ok,t204051_ok]
  decide +kernel
def t178414 : CertTree := (.branch false t204046 [(2,t204047),(4,t204048)])
theorem t178414_ok : checkTreeNode 11 72 12 [2,6,0,1,0,3,7,11,4,5] [] [] t178414 = true := by
  dsimp only [t178414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204046_ok,t204047_ok,t204048_ok]
  decide +kernel
def t178413 : CertTree := (.advance 3 5 t204045)
theorem t178413_ok : checkTreeNode 11 72 12 [2,6,0,1,11,3,7,0,4,5] [] [] t178413 = true := by
  dsimp only [t178413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204045_ok]
  decide +kernel
def t178412 : CertTree := (.advance 2 4 t204044)
theorem t178412_ok : checkTreeNode 11 72 12 [2,6,11,1,0,3,7,0,4,5] [] [] t178412 = true := by
  dsimp only [t178412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204044_ok]
  decide +kernel
def t178411 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178411_ok : checkTreeNode 11 72 12 [2,6,0,1,0,3,7,0,4,5] [11] [] t178411 = true := by
  decide +kernel
def t144526 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t144526_ok : checkTreeNode 11 72 11 [2,0,6,1,0,3,8,10,4,5] [] [] t144526 = true := by
  decide +kernel
def t144525 : CertTree := (.conflictDup 3 5 5 7)
theorem t144525_ok : checkTreeNode 11 72 11 [2,0,6,1,10,3,8,0,4,5] [] [] t144525 = true := by
  decide +kernel
def t144524 : CertTree := (.advance 5 7 t178416)
theorem t144524_ok : checkTreeNode 11 72 11 [2,10,6,1,0,3,8,0,4,5] [] [] t144524 = true := by
  dsimp only [t144524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178416_ok]
  decide +kernel
def t144523 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144523_ok : checkTreeNode 11 72 11 [2,0,6,1,0,3,8,0,4,5] [10] [] t144523 = true := by
  decide +kernel
def t144522 : CertTree := (.advance 7 9 t178415)
theorem t144522_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,10,7,4,5] [] [] t144522 = true := by
  dsimp only [t144522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178415_ok]
  decide +kernel
def t144521 : CertTree := (.conflictDup 3 5 7 9)
theorem t144521_ok : checkTreeNode 11 72 11 [2,6,0,1,10,3,0,7,4,5] [] [] t144521 = true := by
  decide +kernel
def t144520 : CertTree := (.conflictDup 1 3 7 10)
theorem t144520_ok : checkTreeNode 11 72 11 [2,6,10,1,0,3,0,7,4,5] [] [] t144520 = true := by
  decide +kernel
def t144519 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t144519_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,0,7,4,5] [10] [] t144519 = true := by
  decide +kernel
def t144518 : CertTree := (.branch false t178411 [(2,t178412),(4,t178413),(7,t178414)])
theorem t144518_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,7,0,4,5] [] [] t144518 = true := by
  dsimp only [t144518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178411_ok,t178412_ok,t178413_ok,t178414_ok]
  decide +kernel
def t144517 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144517_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,10,5,4,7] [] [] t144517 = true := by
  decide +kernel
def t144516 : CertTree := (.conflictDup 3 5 8 10)
theorem t144516_ok : checkTreeNode 11 72 11 [2,6,0,1,10,3,0,5,4,7] [] [] t144516 = true := by
  decide +kernel
def t144515 : CertTree := (.conflictDup 2 4 8 10)
theorem t144515_ok : checkTreeNode 11 72 11 [2,6,10,1,0,3,0,5,4,7] [] [] t144515 = true := by
  decide +kernel
def t144514 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144514_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,0,5,4,7] [10] [] t144514 = true := by
  decide +kernel
def t105271 : CertTree := (.branch false t144523 [(1,t144524),(4,t144525),(7,t144526)])
theorem t105271_ok : checkTreeNode 11 72 10 [2,0,6,1,0,3,8,0,4,5] [] [] t105271 = true := by
  dsimp only [t105271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144523_ok,t144524_ok,t144525_ok,t144526_ok]
  decide +kernel
def t105270 : CertTree := (.branch false t144519 [(2,t144520),(4,t144521),(6,t144522)])
theorem t105270_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,0,7,4,5] [] [] t105270 = true := by
  dsimp only [t105270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144519_ok,t144520_ok,t144521_ok,t144522_ok]
  decide +kernel
def t105269 : CertTree := (.advance 5 7 t144518)
theorem t105269_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,7,0,4,5] [] [] t105269 = true := by
  dsimp only [t105269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144518_ok]
  decide +kernel
def t105268 : CertTree := (.branch false t144514 [(2,t144515),(4,t144516),(6,t144517)])
theorem t105268_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,0,5,4,7] [] [] t105268 = true := by
  dsimp only [t105268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144514_ok,t144515_ok,t144516_ok,t144517_ok]
  decide +kernel
def t105267 : CertTree := (.conflictDup 5 7 7 9)
theorem t105267_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,9,8,4,6] [] [] t105267 = true := by
  decide +kernel
def t105266 : CertTree := (.conflictDup 3 5 8 10)
theorem t105266_ok : checkTreeNode 11 72 10 [2,5,0,1,9,3,0,8,4,6] [] [] t105266 = true := by
  decide +kernel
def t105265 : CertTree := (.conflictDup 2 4 8 10)
theorem t105265_ok : checkTreeNode 11 72 10 [2,5,9,1,0,3,0,8,4,6] [] [] t105265 = true := by
  decide +kernel
def t105264 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105264_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,0,8,4,6] [9] [] t105264 = true := by
  decide +kernel
def t105263 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105263_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,8,9,4,6] [] [] t105263 = true := by
  decide +kernel
def t105262 : CertTree := (.conflictDup 3 5 8 10)
theorem t105262_ok : checkTreeNode 11 72 10 [2,5,0,1,9,3,8,0,4,6] [] [] t105262 = true := by
  decide +kernel
def t105261 : CertTree := (.conflictDup 2 4 8 10)
theorem t105261_ok : checkTreeNode 11 72 10 [2,5,9,1,0,3,8,0,4,6] [] [] t105261 = true := by
  decide +kernel
def t105260 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105260_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,8,0,4,6] [9] [] t105260 = true := by
  decide +kernel
def t105259 : CertTree := (.conflictDup 5 7 8 10)
theorem t105259_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,9,6,4,8] [] [] t105259 = true := by
  decide +kernel
def t105258 : CertTree := (.conflictDup 4 6 8 10)
theorem t105258_ok : checkTreeNode 11 72 10 [2,5,0,1,9,3,0,6,4,8] [] [] t105258 = true := by
  decide +kernel
def t105257 : CertTree := (.conflictDup 2 4 7 9)
theorem t105257_ok : checkTreeNode 11 72 10 [2,5,9,1,0,3,0,6,4,8] [] [] t105257 = true := by
  decide +kernel
def t105256 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105256_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,0,6,4,8] [9] [] t105256 = true := by
  decide +kernel
def t66212 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t66212_ok : checkTreeNode 11 72 9 [2,0,6,1,0,3,0,8,4,5] [] [] t66212 = true := by
  decide +kernel
def t66211 : CertTree := (.advance 8 10 t105271)
theorem t66211_ok : checkTreeNode 11 72 9 [2,0,6,1,0,3,8,0,4,5] [] [] t66211 = true := by
  dsimp only [t66211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105271_ok]
  decide +kernel
def t66210 : CertTree := (.conflictDup 3 5 8 10)
theorem t66210_ok : checkTreeNode 11 72 9 [2,0,6,1,8,3,0,0,4,5] [] [] t66210 = true := by
  decide +kernel
def t66209 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t66209_ok : checkTreeNode 11 72 9 [2,8,6,1,0,3,0,0,4,5] [] [] t66209 = true := by
  decide +kernel
def t66208 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66208_ok : checkTreeNode 11 72 9 [2,0,6,1,0,3,0,0,4,5] [8] [] t66208 = true := by
  decide +kernel
def t66207 : CertTree := (.advance 8 10 t105270)
theorem t66207_ok : checkTreeNode 11 72 9 [2,6,0,1,0,3,0,7,4,5] [] [] t66207 = true := by
  dsimp only [t66207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105270_ok]
  decide +kernel
def t66206 : CertTree := (.advance 8 10 t105269)
theorem t66206_ok : checkTreeNode 11 72 9 [2,6,0,1,0,3,7,0,4,5] [] [] t66206 = true := by
  dsimp only [t66206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105269_ok]
  decide +kernel
def t66205 : CertTree := (.advance 7 9 t105268)
theorem t66205_ok : checkTreeNode 11 72 9 [2,6,0,1,0,3,0,5,4,7] [] [] t66205 = true := by
  dsimp only [t66205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105268_ok]
  decide +kernel
def t66204 : CertTree := (.branch false t105264 [(2,t105265),(4,t105266),(6,t105267)])
theorem t66204_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,8,4,6] [] [] t66204 = true := by
  dsimp only [t66204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105264_ok,t105265_ok,t105266_ok,t105267_ok]
  decide +kernel
def t66203 : CertTree := (.branch false t105260 [(2,t105261),(4,t105262),(7,t105263)])
theorem t66203_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,8,0,4,6] [] [] t66203 = true := by
  dsimp only [t66203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105260_ok,t105261_ok,t105262_ok,t105263_ok]
  decide +kernel
def t66202 : CertTree := (.dual 2 [(1,p 0x133c739820c6)] [])
theorem t66202_ok : checkTreeNode 11 72 9 [2,5,0,1,8,3,0,0,4,6] [] [] t66202 = true := by
  decide +kernel
def t66201 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t66201_ok : checkTreeNode 11 72 9 [2,5,8,1,0,3,0,0,4,6] [] [] t66201 = true := by
  decide +kernel
def t66200 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66200_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,0,4,6] [8] [] t66200 = true := by
  decide +kernel
def t66199 : CertTree := (.branch false t105256 [(2,t105257),(4,t105258),(6,t105259)])
theorem t66199_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,6,4,8] [] [] t66199 = true := by
  dsimp only [t66199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105256_ok,t105257_ok,t105258_ok,t105259_ok]
  decide +kernel
def t66198 : CertTree := (.dual 10004 [(78,p 0xa94a48a520528e294626494834618828c2),(310,p 0x54a524529029471e31482c418820c2),(930,p 0x54a524529029471a31482c418820c2),(232,p 0x54a524529034629020c6),(698,p 0x2a52922948162948),(1861,p 0x5294)] [])
theorem t66198_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,8,6,4,0] [] [] t66198 = true := by
  decide +kernel
def t66197 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t66197_ok : checkTreeNode 11 72 9 [2,5,0,1,8,3,0,6,4,0] [] [] t66197 = true := by
  decide +kernel
def t66196 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66196_ok : checkTreeNode 11 72 9 [2,5,8,1,0,3,0,6,4,0] [] [] t66196 = true := by
  decide +kernel
def t66195 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66195_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,6,4,0] [8] [] t66195 = true := by
  decide +kernel
def t35031 : CertTree := (.conflictDup 5 7 7 9)
theorem t35031_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,7,6,4,5] [] [] t35031 = true := by
  decide +kernel
def t35030 : CertTree := (.conflictDup 4 6 7 9)
theorem t35030_ok : checkTreeNode 11 72 8 [2,0,0,1,7,3,0,6,4,5] [] [] t35030 = true := by
  decide +kernel
def t35029 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35029_ok : checkTreeNode 11 72 8 [2,0,7,1,0,3,0,6,4,5] [] [] t35029 = true := by
  decide +kernel
def t35028 : CertTree := (.conflictDup 0 2 8 10)
theorem t35028_ok : checkTreeNode 11 72 8 [2,7,0,1,0,3,0,6,4,5] [] [] t35028 = true := by
  decide +kernel
def t35027 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35027_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,0,6,4,5] [7] [] t35027 = true := by
  decide +kernel
def t35026 : CertTree := (.branch false t66208 [(1,t66209),(4,t66210),(6,t66211),(7,t66212)])
theorem t35026_ok : checkTreeNode 11 72 8 [2,0,6,1,0,3,0,0,4,5] [] [] t35026 = true := by
  dsimp only [t35026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66208_ok,t66209_ok,t66210_ok,t66211_ok,t66212_ok]
  decide +kernel
def t35025 : CertTree := (.advance 0 2 t66207)
theorem t35025_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,7,4,5] [] [] t35025 = true := by
  dsimp only [t35025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66207_ok]
  decide +kernel
def t35024 : CertTree := (.advance 0 2 t66206)
theorem t35024_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,7,0,4,5] [] [] t35024 = true := by
  dsimp only [t35024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66206_ok]
  decide +kernel
def t35023 : CertTree := (.conflictDup 0 2 3 5)
theorem t35023_ok : checkTreeNode 11 72 8 [2,6,0,1,7,3,0,0,4,5] [] [] t35023 = true := by
  decide +kernel
def t35022 : CertTree := (.conflictDup 0 2 2 4)
theorem t35022_ok : checkTreeNode 11 72 8 [2,6,7,1,0,3,0,0,4,5] [] [] t35022 = true := by
  decide +kernel
def t35021 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35021_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,0,4,5] [7] [] t35021 = true := by
  decide +kernel
def t35020 : CertTree := (.conflictDup 5 7 8 10)
theorem t35020_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,7,5,4,6] [] [] t35020 = true := by
  decide +kernel
def t35019 : CertTree := (.conflictDup 4 6 8 10)
theorem t35019_ok : checkTreeNode 11 72 8 [2,0,0,1,7,3,0,5,4,6] [] [] t35019 = true := by
  decide +kernel
def t35018 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35018_ok : checkTreeNode 11 72 8 [2,0,7,1,0,3,0,5,4,6] [] [] t35018 = true := by
  decide +kernel
def t35017 : CertTree := (.conflictDup 0 2 7 9)
theorem t35017_ok : checkTreeNode 11 72 8 [2,7,0,1,0,3,0,5,4,6] [] [] t35017 = true := by
  decide +kernel
def t35016 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35016_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,0,5,4,6] [7] [] t35016 = true := by
  decide +kernel
def t35015 : CertTree := (.advance 0 2 t66205)
theorem t35015_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,5,4,7] [] [] t35015 = true := by
  dsimp only [t35015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66205_ok]
  decide +kernel
def t35014 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t35014_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,7,5,4,0] [] [] t35014 = true := by
  decide +kernel
def t35013 : CertTree := (.conflictDup 0 2 3 5)
theorem t35013_ok : checkTreeNode 11 72 8 [2,6,0,1,7,3,0,5,4,0] [] [] t35013 = true := by
  decide +kernel
def t35012 : CertTree := (.conflictDup 0 2 2 4)
theorem t35012_ok : checkTreeNode 11 72 8 [2,6,7,1,0,3,0,5,4,0] [] [] t35012 = true := by
  decide +kernel
def t35011 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35011_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,5,4,0] [7] [] t35011 = true := by
  decide +kernel
def t35010 : CertTree := (.branch false t66200 [(2,t66201),(4,t66202),(6,t66203),(7,t66204)])
theorem t35010_ok : checkTreeNode 11 72 8 [2,5,0,1,0,3,0,0,4,6] [] [] t35010 = true := by
  dsimp only [t35010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66200_ok,t66201_ok,t66202_ok,t66203_ok,t66204_ok]
  decide +kernel
def t35009 : CertTree := (.branch false t66195 [(2,t66196),(4,t66197),(6,t66198),(9,t66199)])
theorem t35009_ok : checkTreeNode 11 72 8 [2,5,0,1,0,3,0,6,4,0] [] [] t35009 = true := by
  dsimp only [t35009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66195_ok,t66196_ok,t66197_ok,t66198_ok,t66199_ok]
  decide +kernel
def t15614 : CertTree := (.branch false t35027 [(1,t35028),(2,t35029),(4,t35030),(6,t35031)])
theorem t15614_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,6,4,5] [] [] t15614 = true := by
  dsimp only [t15614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35027_ok,t35028_ok,t35029_ok,t35030_ok,t35031_ok]
  decide +kernel
def t15613 : CertTree := (.conflictDup 5 7 8 10)
theorem t15613_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,6,0,4,5] [] [] t15613 = true := by
  decide +kernel
def t15612 : CertTree := (.conflictDup 4 6 8 10)
theorem t15612_ok : checkTreeNode 11 72 7 [2,0,0,1,6,3,0,0,4,5] [] [] t15612 = true := by
  decide +kernel
def t15611 : CertTree := (.advance 2 4 t35026)
theorem t15611_ok : checkTreeNode 11 72 7 [2,0,6,1,0,3,0,0,4,5] [] [] t15611 = true := by
  dsimp only [t15611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35026_ok]
  decide +kernel
def t15610 : CertTree := (.branch false t35021 [(2,t35022),(4,t35023),(6,t35024),(7,t35025)])
theorem t15610_ok : checkTreeNode 11 72 7 [2,6,0,1,0,3,0,0,4,5] [] [] t15610 = true := by
  dsimp only [t15610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35021_ok,t35022_ok,t35023_ok,t35024_ok,t35025_ok]
  decide +kernel
def t15609 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t15609_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,0,4,5] [6] [] t15609 = true := by
  decide +kernel
def t15608 : CertTree := (.branch false t35016 [(1,t35017),(2,t35018),(4,t35019),(6,t35020)])
theorem t15608_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,5,4,6] [] [] t15608 = true := by
  dsimp only [t15608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35016_ok,t35017_ok,t35018_ok,t35019_ok,t35020_ok]
  decide +kernel
def t15607 : CertTree := (.conflictDup 5 7 7 9)
theorem t15607_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,6,5,4,0] [] [] t15607 = true := by
  decide +kernel
def t15606 : CertTree := (.conflictDup 4 6 7 9)
theorem t15606_ok : checkTreeNode 11 72 7 [2,0,0,1,6,3,0,5,4,0] [] [] t15606 = true := by
  decide +kernel
def t15605 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t15605_ok : checkTreeNode 11 72 7 [2,0,6,1,0,3,0,5,4,0] [] [] t15605 = true := by
  decide +kernel
def t15604 : CertTree := (.branch false t35011 [(2,t35012),(4,t35013),(6,t35014),(9,t35015)])
theorem t15604_ok : checkTreeNode 11 72 7 [2,6,0,1,0,3,0,5,4,0] [] [] t15604 = true := by
  dsimp only [t15604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35011_ok,t35012_ok,t35013_ok,t35014_ok,t35015_ok]
  decide +kernel
def t15603 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t15603_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,5,4,0] [6] [] t15603 = true := by
  decide +kernel
def t15602 : CertTree := (.advance 0 2 t35010)
theorem t15602_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,0,4,6] [] [] t15602 = true := by
  dsimp only [t15602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35010_ok]
  decide +kernel
def t15601 : CertTree := (.advance 0 2 t35009)
theorem t15601_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,6,4,0] [] [] t15601 = true := by
  dsimp only [t15601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35009_ok]
  decide +kernel
def t15600 : CertTree := (.dual 20 [(1,p 0x1529492a520e25061e39482c418820c2),(1,p 0x1529492a4a0e21061e39482c418820c2),(1,p 0x1529492a4a0e21061e394824418820c2),(3,p 0x5294)] [])
theorem t15600_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,6,0,4,0] [] [] t15600 = true := by
  decide +kernel
def t15599 : CertTree := (.conflictDup 0 2 3 5)
theorem t15599_ok : checkTreeNode 11 72 7 [2,5,0,1,6,3,0,0,4,0] [] [] t15599 = true := by
  decide +kernel
def t15598 : CertTree := (.conflictDup 0 2 2 4)
theorem t15598_ok : checkTreeNode 11 72 7 [2,5,6,1,0,3,0,0,4,0] [] [] t15598 = true := by
  decide +kernel
def t15597 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t15597_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,0,4,0] [6] [] t15597 = true := by
  decide +kernel
def t5340 : CertTree := (.branch false t15609 [(1,t15610),(2,t15611),(4,t15612),(6,t15613),(7,t15614)])
theorem t5340_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,0,4,5] [] [] t5340 = true := by
  dsimp only [t5340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15609_ok,t15610_ok,t15611_ok,t15612_ok,t15613_ok,t15614_ok]
  decide +kernel
def t5339 : CertTree := (.branch false t15603 [(1,t15604),(2,t15605),(4,t15606),(6,t15607),(9,t15608)])
theorem t5339_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,5,4,0] [] [] t5339 = true := by
  dsimp only [t5339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15603_ok,t15604_ok,t15605_ok,t15606_ok,t15607_ok,t15608_ok]
  decide +kernel
def t5338 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(1,p 0x294a0a1082)] [])
theorem t5338_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,5,0,4,0] [] [] t5338 = true := by
  decide +kernel
def t5337 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t5337_ok : checkTreeNode 11 72 6 [2,0,0,1,5,3,0,0,4,0] [] [] t5337 = true := by
  decide +kernel
def t5336 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t5336_ok : checkTreeNode 11 72 6 [2,0,5,1,0,3,0,0,4,0] [] [] t5336 = true := by
  decide +kernel
def t5335 : CertTree := (.branch false t15597 [(2,t15598),(4,t15599),(6,t15600),(7,t15601),(9,t15602)])
theorem t5335_ok : checkTreeNode 11 72 6 [2,5,0,1,0,3,0,0,4,0] [] [] t5335 = true := by
  dsimp only [t5335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15597_ok,t15598_ok,t15599_ok,t15600_ok,t15601_ok,t15602_ok]
  decide +kernel
def t5334 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t5334_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,0,4,0] [5] [] t5334 = true := by
  decide +kernel
def t1424 : CertTree := (.branch false t5334 [(1,t5335),(2,t5336),(4,t5337),(6,t5338),(7,t5339),(9,t5340)])
theorem t1424_ok : checkTreeNode 11 72 5 [2,0,0,1,0,3,0,0,4,0] [] [] t1424 = true := by
  dsimp only [t1424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5334_ok,t5335_ok,t5336_ok,t5337_ok,t5338_ok,t5339_ok,t5340_ok]
  decide +kernel
end Pure11L72
