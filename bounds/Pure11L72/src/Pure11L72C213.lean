import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229489 : CertTree := (.conflictDup 4 7 7 9)
theorem t229489_ok : checkTreeNode 11 72 17 [7,1,11,9,5,10,3,16,2,4] [] [] t229489 = true := by
  decide +kernel
def t229488 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229488_ok : checkTreeNode 11 72 17 [7,1,11,9,5,10,3,0,2,4] [16] [] t229488 = true := by
  decide +kernel
def t227714 : CertTree := (.branch false t229488 [(7,t229489)])
theorem t227714_ok : checkTreeNode 11 72 16 [7,1,11,9,5,10,3,0,2,4] [] [] t227714 = true := by
  dsimp only [t227714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229488_ok,t229489_ok]
  decide +kernel
def t224351 : CertTree := (.advance 4 6 t227714)
theorem t224351_ok : checkTreeNode 11 72 15 [7,1,11,9,5,10,3,0,2,4] [] [] t224351 = true := by
  dsimp only [t224351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227714_ok]
  decide +kernel
def t217045 : CertTree := (.conflictDup 0 3 7 10)
theorem t217045_ok : checkTreeNode 11 72 14 [5,1,13,3,4,11,12,9,8,2] [] [] t217045 = true := by
  decide +kernel
def t217044 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217044_ok : checkTreeNode 11 72 14 [5,1,0,3,4,11,12,9,8,2] [13] [] t217044 = true := by
  decide +kernel
def t217043 : CertTree := (.conflictDup 1 5 7 9)
theorem t217043_ok : checkTreeNode 11 72 14 [5,1,13,3,4,10,8,12,9,2] [] [] t217043 = true := by
  decide +kernel
def t217042 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217042_ok : checkTreeNode 11 72 14 [5,1,0,3,4,10,8,12,9,2] [13] [] t217042 = true := by
  decide +kernel
def t217041 : CertTree := (.conflictDup 5 7 7 10)
theorem t217041_ok : checkTreeNode 11 72 14 [5,1,0,3,4,8,13,10,9,2] [] [] t217041 = true := by
  decide +kernel
def t217040 : CertTree := (.conflictDup 1 5 7 10)
theorem t217040_ok : checkTreeNode 11 72 14 [5,1,13,3,4,8,0,10,9,2] [] [] t217040 = true := by
  decide +kernel
def t217039 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t217039_ok : checkTreeNode 11 72 14 [5,1,0,3,4,8,0,10,9,2] [13] [] t217039 = true := by
  decide +kernel
def t217038 : CertTree := (.conflictDup 4 7 7 9)
theorem t217038_ok : checkTreeNode 11 72 14 [5,1,0,3,4,8,10,13,9,2] [] [] t217038 = true := by
  decide +kernel
def t217037 : CertTree := (.conflictDup 0 4 4 7)
theorem t217037_ok : checkTreeNode 11 72 14 [5,1,13,3,4,8,10,0,9,2] [] [] t217037 = true := by
  decide +kernel
def t217036 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217036_ok : checkTreeNode 11 72 14 [5,1,0,3,4,8,10,0,9,2] [13] [] t217036 = true := by
  decide +kernel
def t216646 : CertTree := (.conflictDup 0 3 6 9)
theorem t216646_ok : checkTreeNode 11 72 14 [7,1,10,0,5,9,3,13,2,4] [] [] t216646 = true := by
  decide +kernel
def t216645 : CertTree := (.conflictDup 0 3 3 5)
theorem t216645_ok : checkTreeNode 11 72 14 [7,1,10,13,5,9,3,0,2,4] [] [] t216645 = true := by
  decide +kernel
def t216644 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t216644_ok : checkTreeNode 11 72 14 [7,1,10,0,5,9,3,0,2,4] [13] [] t216644 = true := by
  decide +kernel
def t216643 : CertTree := (.advance 3 5 t224351)
theorem t216643_ok : checkTreeNode 11 72 14 [7,1,11,9,5,10,3,0,2,4] [] [] t216643 = true := by
  dsimp only [t216643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224351_ok]
  decide +kernel
def t216642 : CertTree := (.conflictDup 2 4 7 9)
theorem t216642_ok : checkTreeNode 11 72 14 [7,1,10,5,0,9,3,13,2,4] [] [] t216642 = true := by
  decide +kernel
def t216641 : CertTree := (.conflictDup 0 3 3 5)
theorem t216641_ok : checkTreeNode 11 72 14 [7,1,10,5,13,9,3,0,2,4] [] [] t216641 = true := by
  decide +kernel
def t216640 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216640_ok : checkTreeNode 11 72 14 [7,1,10,5,0,9,3,0,2,4] [13] [] t216640 = true := by
  decide +kernel
def t201970 : CertTree := (.conflictDup 3 6 7 10)
theorem t201970_ok : checkTreeNode 11 72 13 [5,1,0,3,4,12,11,9,8,2] [] [] t201970 = true := by
  decide +kernel
def t201969 : CertTree := (.conflictDup 2 5 7 10)
theorem t201969_ok : checkTreeNode 11 72 13 [5,1,12,3,4,0,11,9,8,2] [] [] t201969 = true := by
  decide +kernel
def t201968 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201968_ok : checkTreeNode 11 72 13 [5,1,0,3,4,0,11,9,8,2] [12] [] t201968 = true := by
  decide +kernel
def t201967 : CertTree := (.branch false t217044 [(2,t217045)])
theorem t201967_ok : checkTreeNode 11 72 13 [5,1,0,3,4,11,12,9,8,2] [] [] t201967 = true := by
  dsimp only [t201967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217044_ok,t217045_ok]
  decide +kernel
def t201966 : CertTree := (.conflictDup 2 5 7 10)
theorem t201966_ok : checkTreeNode 11 72 13 [5,1,12,3,4,11,0,9,8,2] [] [] t201966 = true := by
  decide +kernel
def t201965 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t201965_ok : checkTreeNode 11 72 13 [5,1,0,3,4,11,0,9,8,2] [12] [] t201965 = true := by
  decide +kernel
def t201964 : CertTree := (.conflictDup 5 7 7 10)
theorem t201964_ok : checkTreeNode 11 72 13 [5,1,0,3,4,12,9,11,8,2] [] [] t201964 = true := by
  decide +kernel
def t201963 : CertTree := (.conflictDup 0 4 7 10)
theorem t201963_ok : checkTreeNode 11 72 13 [5,1,12,3,4,0,9,11,8,2] [] [] t201963 = true := by
  decide +kernel
def t201962 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201962_ok : checkTreeNode 11 72 13 [5,1,0,3,4,0,9,11,8,2] [12] [] t201962 = true := by
  decide +kernel
def t201961 : CertTree := (.conflictDup 5 7 7 9)
theorem t201961_ok : checkTreeNode 11 72 13 [5,1,0,3,4,11,9,12,8,2] [] [] t201961 = true := by
  decide +kernel
def t201960 : CertTree := (.conflictDup 1 5 5 7)
theorem t201960_ok : checkTreeNode 11 72 13 [5,1,12,3,4,11,9,0,8,2] [] [] t201960 = true := by
  decide +kernel
def t201959 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t201959_ok : checkTreeNode 11 72 13 [5,1,0,3,4,11,9,0,8,2] [12] [] t201959 = true := by
  decide +kernel
def t201958 : CertTree := (.conflictDup 5 7 7 10)
theorem t201958_ok : checkTreeNode 11 72 13 [5,1,0,3,4,9,12,11,8,2] [] [] t201958 = true := by
  decide +kernel
def t201957 : CertTree := (.conflictDup 0 4 7 10)
theorem t201957_ok : checkTreeNode 11 72 13 [5,1,12,3,4,9,0,11,8,2] [] [] t201957 = true := by
  decide +kernel
def t201956 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201956_ok : checkTreeNode 11 72 13 [5,1,0,3,4,9,0,11,8,2] [12] [] t201956 = true := by
  decide +kernel
def t201955 : CertTree := (.conflictDup 5 7 7 9)
theorem t201955_ok : checkTreeNode 11 72 13 [5,1,0,3,4,9,11,12,8,2] [] [] t201955 = true := by
  decide +kernel
def t201954 : CertTree := (.conflictDup 1 5 5 7)
theorem t201954_ok : checkTreeNode 11 72 13 [5,1,12,3,4,9,11,0,8,2] [] [] t201954 = true := by
  decide +kernel
def t201953 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201953_ok : checkTreeNode 11 72 13 [5,1,0,3,4,9,11,0,8,2] [12] [] t201953 = true := by
  decide +kernel
def t201952 : CertTree := (.conflictDup 3 6 7 10)
theorem t201952_ok : checkTreeNode 11 72 13 [5,1,0,3,4,12,10,8,9,2] [] [] t201952 = true := by
  decide +kernel
def t201951 : CertTree := (.conflictDup 2 5 7 10)
theorem t201951_ok : checkTreeNode 11 72 13 [5,1,12,3,4,0,10,8,9,2] [] [] t201951 = true := by
  decide +kernel
def t201950 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201950_ok : checkTreeNode 11 72 13 [5,1,0,3,4,0,10,8,9,2] [12] [] t201950 = true := by
  decide +kernel
def t201949 : CertTree := (.conflictDup 3 6 7 9)
theorem t201949_ok : checkTreeNode 11 72 13 [5,1,0,3,4,12,8,10,9,2] [] [] t201949 = true := by
  decide +kernel
def t201948 : CertTree := (.conflictDup 0 4 7 10)
theorem t201948_ok : checkTreeNode 11 72 13 [5,1,12,3,4,0,8,10,9,2] [] [] t201948 = true := by
  decide +kernel
def t201947 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201947_ok : checkTreeNode 11 72 13 [5,1,0,3,4,0,8,10,9,2] [12] [] t201947 = true := by
  decide +kernel
def t201946 : CertTree := (.branch false t217042 [(2,t217043)])
theorem t201946_ok : checkTreeNode 11 72 13 [5,1,0,3,4,10,8,12,9,2] [] [] t201946 = true := by
  dsimp only [t201946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217042_ok,t217043_ok]
  decide +kernel
def t201945 : CertTree := (.conflictDup 0 3 5 7)
theorem t201945_ok : checkTreeNode 11 72 13 [5,1,12,3,4,10,8,0,9,2] [] [] t201945 = true := by
  decide +kernel
def t201944 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201944_ok : checkTreeNode 11 72 13 [5,1,0,3,4,10,8,0,9,2] [12] [] t201944 = true := by
  decide +kernel
def t201943 : CertTree := (.branch false t217039 [(2,t217040),(6,t217041)])
theorem t201943_ok : checkTreeNode 11 72 13 [5,1,0,3,4,8,0,10,9,2] [] [] t201943 = true := by
  dsimp only [t201943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217039_ok,t217040_ok,t217041_ok]
  decide +kernel
def t201942 : CertTree := (.branch false t217036 [(2,t217037),(7,t217038)])
theorem t201942_ok : checkTreeNode 11 72 13 [5,1,0,3,4,8,10,0,9,2] [] [] t201942 = true := by
  dsimp only [t201942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217036_ok,t217037_ok,t217038_ok]
  decide +kernel
def t200706 : CertTree := (.branch false t216644 [(3,t216645),(7,t216646)])
theorem t200706_ok : checkTreeNode 11 72 13 [7,1,10,0,5,9,3,0,2,4] [] [] t200706 = true := by
  dsimp only [t200706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216644_ok,t216645_ok,t216646_ok]
  decide +kernel
def t200705 : CertTree := (.advance 5 7 t216643)
theorem t200705_ok : checkTreeNode 11 72 13 [7,1,11,9,5,10,3,0,2,4] [] [] t200705 = true := by
  dsimp only [t200705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216643_ok]
  decide +kernel
def t200704 : CertTree := (.conflictDup 0 3 7 10)
theorem t200704_ok : checkTreeNode 11 72 13 [7,1,10,9,5,0,3,12,2,4] [] [] t200704 = true := by
  decide +kernel
def t200703 : CertTree := (.conflictDup 1 4 4 7)
theorem t200703_ok : checkTreeNode 11 72 13 [7,1,10,9,5,12,3,0,2,4] [] [] t200703 = true := by
  decide +kernel
def t200702 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200702_ok : checkTreeNode 11 72 13 [7,1,10,9,5,0,3,0,2,4] [12] [] t200702 = true := by
  decide +kernel
def t200701 : CertTree := (.conflictDup 5 7 7 9)
theorem t200701_ok : checkTreeNode 11 72 13 [7,1,9,0,5,11,3,12,2,4] [] [] t200701 = true := by
  decide +kernel
def t200700 : CertTree := (.conflictDup 0 3 3 5)
theorem t200700_ok : checkTreeNode 11 72 13 [7,1,9,12,5,11,3,0,2,4] [] [] t200700 = true := by
  decide +kernel
def t200699 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200699_ok : checkTreeNode 11 72 13 [7,1,9,0,5,11,3,0,2,4] [12] [] t200699 = true := by
  decide +kernel
def t200698 : CertTree := (.conflictDup 1 4 6 10)
theorem t200698_ok : checkTreeNode 11 72 13 [7,1,9,11,5,0,3,12,2,4] [] [] t200698 = true := by
  decide +kernel
def t200697 : CertTree := (.conflictDup 2 4 4 7)
theorem t200697_ok : checkTreeNode 11 72 13 [7,1,9,11,5,12,3,0,2,4] [] [] t200697 = true := by
  decide +kernel
def t200696 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200696_ok : checkTreeNode 11 72 13 [7,1,9,11,5,0,3,0,2,4] [12] [] t200696 = true := by
  decide +kernel
def t200695 : CertTree := (.branch false t216640 [(4,t216641),(7,t216642)])
theorem t200695_ok : checkTreeNode 11 72 13 [7,1,10,5,0,9,3,0,2,4] [] [] t200695 = true := by
  dsimp only [t200695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216640_ok,t216641_ok,t216642_ok]
  decide +kernel
def t175519 : CertTree := (.branch false t201968 [(2,t201969),(5,t201970)])
theorem t175519_ok : checkTreeNode 11 72 12 [5,1,0,3,4,0,11,9,8,2] [] [] t175519 = true := by
  dsimp only [t175519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201968_ok,t201969_ok,t201970_ok]
  decide +kernel
def t175518 : CertTree := (.branch false t201965 [(2,t201966),(6,t201967)])
theorem t175518_ok : checkTreeNode 11 72 12 [5,1,0,3,4,11,0,9,8,2] [] [] t175518 = true := by
  dsimp only [t175518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201965_ok,t201966_ok,t201967_ok]
  decide +kernel
def t175517 : CertTree := (.conflictDup 1 5 7 10)
theorem t175517_ok : checkTreeNode 11 72 12 [5,1,11,3,4,0,0,9,8,2] [] [] t175517 = true := by
  decide +kernel
def t175516 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t175516_ok : checkTreeNode 11 72 12 [5,1,0,3,4,0,0,9,8,2] [11] [] t175516 = true := by
  decide +kernel
def t175515 : CertTree := (.branch false t201962 [(2,t201963),(5,t201964)])
theorem t175515_ok : checkTreeNode 11 72 12 [5,1,0,3,4,0,9,11,8,2] [] [] t175515 = true := by
  dsimp only [t175515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201962_ok,t201963_ok,t201964_ok]
  decide +kernel
def t175514 : CertTree := (.branch false t201959 [(2,t201960),(7,t201961)])
theorem t175514_ok : checkTreeNode 11 72 12 [5,1,0,3,4,11,9,0,8,2] [] [] t175514 = true := by
  dsimp only [t175514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201959_ok,t201960_ok,t201961_ok]
  decide +kernel
def t175513 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t175513_ok : checkTreeNode 11 72 12 [5,1,11,3,4,0,9,0,8,2] [] [] t175513 = true := by
  decide +kernel
def t175512 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t175512_ok : checkTreeNode 11 72 12 [5,1,0,3,4,0,9,0,8,2] [11] [] t175512 = true := by
  decide +kernel
def t175511 : CertTree := (.branch false t201956 [(2,t201957),(6,t201958)])
theorem t175511_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,0,11,8,2] [] [] t175511 = true := by
  dsimp only [t175511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201956_ok,t201957_ok,t201958_ok]
  decide +kernel
def t175510 : CertTree := (.branch false t201953 [(2,t201954),(7,t201955)])
theorem t175510_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,11,0,8,2] [] [] t175510 = true := by
  dsimp only [t175510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201953_ok,t201954_ok,t201955_ok]
  decide +kernel
def t175509 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t175509_ok : checkTreeNode 11 72 12 [5,1,11,3,4,9,0,0,8,2] [] [] t175509 = true := by
  decide +kernel
def t175508 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175508_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,0,0,8,2] [11] [] t175508 = true := by
  decide +kernel
def t175507 : CertTree := (.branch false t201950 [(2,t201951),(5,t201952)])
theorem t175507_ok : checkTreeNode 11 72 12 [5,1,0,3,4,0,10,8,9,2] [] [] t175507 = true := by
  dsimp only [t175507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201950_ok,t201951_ok,t201952_ok]
  decide +kernel
def t175506 : CertTree := (.conflictDup 5 7 7 10)
theorem t175506_ok : checkTreeNode 11 72 12 [5,1,0,3,4,11,9,8,10,2] [] [] t175506 = true := by
  decide +kernel
def t175505 : CertTree := (.conflictDup 1 3 8 10)
theorem t175505_ok : checkTreeNode 11 72 12 [5,1,11,3,4,0,9,8,10,2] [] [] t175505 = true := by
  decide +kernel
def t175504 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175504_ok : checkTreeNode 11 72 12 [5,1,0,3,4,0,9,8,10,2] [11] [] t175504 = true := by
  decide +kernel
def t175503 : CertTree := (.conflictDup 5 7 7 10)
theorem t175503_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,11,8,10,2] [] [] t175503 = true := by
  decide +kernel
def t175502 : CertTree := (.conflictDup 1 3 8 10)
theorem t175502_ok : checkTreeNode 11 72 12 [5,1,11,3,4,9,0,8,10,2] [] [] t175502 = true := by
  decide +kernel
def t175501 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175501_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,0,8,10,2] [11] [] t175501 = true := by
  decide +kernel
def t175500 : CertTree := (.conflictDup 4 6 8 10)
theorem t175500_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,10,8,11,2] [] [] t175500 = true := by
  decide +kernel
def t175499 : CertTree := (.conflictDup 2 5 6 8)
theorem t175499_ok : checkTreeNode 11 72 12 [5,1,11,3,4,9,10,8,0,2] [] [] t175499 = true := by
  decide +kernel
def t175498 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175498_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,10,8,0,2] [11] [] t175498 = true := by
  decide +kernel
def t175497 : CertTree := (.branch false t201947 [(2,t201948),(5,t201949)])
theorem t175497_ok : checkTreeNode 11 72 12 [5,1,0,3,4,0,8,10,9,2] [] [] t175497 = true := by
  dsimp only [t175497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201947_ok,t201948_ok,t201949_ok]
  decide +kernel
def t175496 : CertTree := (.branch false t201944 [(2,t201945),(7,t201946)])
theorem t175496_ok : checkTreeNode 11 72 12 [5,1,0,3,4,10,8,0,9,2] [] [] t175496 = true := by
  dsimp only [t175496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201944_ok,t201945_ok,t201946_ok]
  decide +kernel
def t175495 : CertTree := (.conflictDup 5 7 7 9)
theorem t175495_ok : checkTreeNode 11 72 12 [5,1,0,3,4,11,8,9,10,2] [] [] t175495 = true := by
  decide +kernel
def t175494 : CertTree := (.conflictDup 1 3 8 10)
theorem t175494_ok : checkTreeNode 11 72 12 [5,1,11,3,4,0,8,9,10,2] [] [] t175494 = true := by
  decide +kernel
def t175493 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175493_ok : checkTreeNode 11 72 12 [5,1,0,3,4,0,8,9,10,2] [11] [] t175493 = true := by
  decide +kernel
def t175492 : CertTree := (.conflictDup 4 7 7 9)
theorem t175492_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,8,11,10,2] [] [] t175492 = true := by
  decide +kernel
def t175491 : CertTree := (.conflictDup 1 3 8 10)
theorem t175491_ok : checkTreeNode 11 72 12 [5,1,11,3,4,9,8,0,10,2] [] [] t175491 = true := by
  decide +kernel
def t175490 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175490_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,8,0,10,2] [11] [] t175490 = true := by
  decide +kernel
def t175489 : CertTree := (.conflictDup 4 6 8 10)
theorem t175489_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,8,10,11,2] [] [] t175489 = true := by
  decide +kernel
def t175488 : CertTree := (.conflictDup 2 5 6 8)
theorem t175488_ok : checkTreeNode 11 72 12 [5,1,11,3,4,9,8,10,0,2] [] [] t175488 = true := by
  decide +kernel
def t175487 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175487_ok : checkTreeNode 11 72 12 [5,1,0,3,4,9,8,10,0,2] [11] [] t175487 = true := by
  decide +kernel
def t175486 : CertTree := (.advance 4 6 t201943)
theorem t175486_ok : checkTreeNode 11 72 12 [5,1,0,3,4,8,0,10,9,2] [] [] t175486 = true := by
  dsimp only [t175486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201943_ok]
  decide +kernel
def t175485 : CertTree := (.advance 4 6 t201942)
theorem t175485_ok : checkTreeNode 11 72 12 [5,1,0,3,4,8,10,0,9,2] [] [] t175485 = true := by
  dsimp only [t175485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201942_ok]
  decide +kernel
def t175484 : CertTree := (.conflictDup 4 7 7 10)
theorem t175484_ok : checkTreeNode 11 72 12 [5,1,0,3,4,8,10,9,11,2] [] [] t175484 = true := by
  decide +kernel
def t175483 : CertTree := (.conflictDup 1 5 6 8)
theorem t175483_ok : checkTreeNode 11 72 12 [5,1,11,3,4,8,10,9,0,2] [] [] t175483 = true := by
  decide +kernel
def t175482 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175482_ok : checkTreeNode 11 72 12 [5,1,0,3,4,8,10,9,0,2] [11] [] t175482 = true := by
  decide +kernel
def t173961 : CertTree := (.conflictDup 4 7 7 10)
theorem t173961_ok : checkTreeNode 11 72 12 [7,1,0,10,5,9,3,11,2,4] [] [] t173961 = true := by
  decide +kernel
def t173960 : CertTree := (.conflictDup 1 3 5 7)
theorem t173960_ok : checkTreeNode 11 72 12 [7,1,11,10,5,9,3,0,2,4] [] [] t173960 = true := by
  decide +kernel
def t173959 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173959_ok : checkTreeNode 11 72 12 [7,1,0,10,5,9,3,0,2,4] [11] [] t173959 = true := by
  decide +kernel
def t173958 : CertTree := (.advance 5 7 t200706)
theorem t173958_ok : checkTreeNode 11 72 12 [7,1,10,0,5,9,3,0,2,4] [] [] t173958 = true := by
  dsimp only [t173958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200706_ok]
  decide +kernel
def t173957 : CertTree := (.conflictDup 5 7 7 9)
theorem t173957_ok : checkTreeNode 11 72 12 [7,1,0,9,5,10,3,11,2,4] [] [] t173957 = true := by
  decide +kernel
def t173956 : CertTree := (.advance 1 3 t200705)
theorem t173956_ok : checkTreeNode 11 72 12 [7,1,11,9,5,10,3,0,2,4] [] [] t173956 = true := by
  dsimp only [t173956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200705_ok]
  decide +kernel
def t173955 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173955_ok : checkTreeNode 11 72 12 [7,1,0,9,5,10,3,0,2,4] [11] [] t173955 = true := by
  decide +kernel
def t173954 : CertTree := (.branch false t200702 [(5,t200703),(7,t200704)])
theorem t173954_ok : checkTreeNode 11 72 12 [7,1,10,9,5,0,3,0,2,4] [] [] t173954 = true := by
  dsimp only [t173954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200702_ok,t200703_ok,t200704_ok]
  decide +kernel
def t173953 : CertTree := (.conflictDup 0 3 7 10)
theorem t173953_ok : checkTreeNode 11 72 12 [7,1,9,0,5,0,3,11,2,4] [] [] t173953 = true := by
  decide +kernel
def t173952 : CertTree := (.branch false t200699 [(3,t200700),(7,t200701)])
theorem t173952_ok : checkTreeNode 11 72 12 [7,1,9,0,5,11,3,0,2,4] [] [] t173952 = true := by
  dsimp only [t173952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200699_ok,t200700_ok,t200701_ok]
  decide +kernel
def t173951 : CertTree := (.branch false t200696 [(5,t200697),(7,t200698)])
theorem t173951_ok : checkTreeNode 11 72 12 [7,1,9,11,5,0,3,0,2,4] [] [] t173951 = true := by
  dsimp only [t173951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200696_ok,t200697_ok,t200698_ok]
  decide +kernel
def t173950 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t173950_ok : checkTreeNode 11 72 12 [7,1,9,0,5,0,3,0,2,4] [11] [] t173950 = true := by
  decide +kernel
def t173949 : CertTree := (.dual 4 [(1,p 0x1220c4)] [])
theorem t173949_ok : checkTreeNode 11 72 12 [7,1,0,5,10,9,3,11,2,4] [] [] t173949 = true := by
  decide +kernel
def t173948 : CertTree := (.conflictDup 1 3 5 7)
theorem t173948_ok : checkTreeNode 11 72 12 [7,1,11,5,10,9,3,0,2,4] [] [] t173948 = true := by
  decide +kernel
def t173947 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173947_ok : checkTreeNode 11 72 12 [7,1,0,5,10,9,3,0,2,4] [11] [] t173947 = true := by
  decide +kernel
def t173946 : CertTree := (.advance 5 7 t200695)
theorem t173946_ok : checkTreeNode 11 72 12 [7,1,10,5,0,9,3,0,2,4] [] [] t173946 = true := by
  dsimp only [t173946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200695_ok]
  decide +kernel
def t173945 : CertTree := (.conflictDup 5 7 7 9)
theorem t173945_ok : checkTreeNode 11 72 12 [7,1,0,5,9,10,3,11,2,4] [] [] t173945 = true := by
  decide +kernel
def t173944 : CertTree := (.conflictDup 0 3 4 6)
theorem t173944_ok : checkTreeNode 11 72 12 [7,1,11,5,9,10,3,0,2,4] [] [] t173944 = true := by
  decide +kernel
def t173943 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173943_ok : checkTreeNode 11 72 12 [7,1,0,5,9,10,3,0,2,4] [11] [] t173943 = true := by
  decide +kernel
def t140957 : CertTree := (.branch false t175516 [(2,t175517),(5,t175518),(6,t175519)])
theorem t140957_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,0,9,8,2] [] [] t140957 = true := by
  dsimp only [t140957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175516_ok,t175517_ok,t175518_ok,t175519_ok]
  decide +kernel
def t140956 : CertTree := (.branch false t175512 [(2,t175513),(5,t175514),(7,t175515)])
theorem t140956_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,9,0,8,2] [] [] t140956 = true := by
  dsimp only [t140956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175512_ok,t175513_ok,t175514_ok,t175515_ok]
  decide +kernel
def t140955 : CertTree := (.branch false t175508 [(2,t175509),(6,t175510),(7,t175511)])
theorem t140955_ok : checkTreeNode 11 72 11 [5,1,0,3,4,9,0,0,8,2] [] [] t140955 = true := by
  dsimp only [t140955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175508_ok,t175509_ok,t175510_ok,t175511_ok]
  decide +kernel
def t140954 : CertTree := (.advance 8 10 t175507)
theorem t140954_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,10,8,9,2] [] [] t140954 = true := by
  dsimp only [t140954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175507_ok]
  decide +kernel
def t140953 : CertTree := (.conflictDup 3 6 7 9)
theorem t140953_ok : checkTreeNode 11 72 11 [5,1,0,3,4,10,0,8,9,2] [] [] t140953 = true := by
  decide +kernel
def t140952 : CertTree := (.conflictDup 1 3 8 10)
theorem t140952_ok : checkTreeNode 11 72 11 [5,1,10,3,4,0,0,8,9,2] [] [] t140952 = true := by
  decide +kernel
def t140951 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t140951_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,0,8,9,2] [10] [] t140951 = true := by
  decide +kernel
def t140950 : CertTree := (.branch false t175504 [(2,t175505),(5,t175506)])
theorem t140950_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,9,8,10,2] [] [] t140950 = true := by
  dsimp only [t140950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175504_ok,t175505_ok,t175506_ok]
  decide +kernel
def t140949 : CertTree := (.conflictDup 3 6 6 8)
theorem t140949_ok : checkTreeNode 11 72 11 [5,1,0,3,4,10,9,8,0,2] [] [] t140949 = true := by
  decide +kernel
def t140948 : CertTree := (.conflictDup 2 5 6 8)
theorem t140948_ok : checkTreeNode 11 72 11 [5,1,10,3,4,0,9,8,0,2] [] [] t140948 = true := by
  decide +kernel
def t140947 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t140947_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,9,8,0,2] [10] [] t140947 = true := by
  decide +kernel
def t140946 : CertTree := (.branch false t175501 [(2,t175502),(6,t175503)])
theorem t140946_ok : checkTreeNode 11 72 11 [5,1,0,3,4,9,0,8,10,2] [] [] t140946 = true := by
  dsimp only [t140946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175501_ok,t175502_ok,t175503_ok]
  decide +kernel
def t140945 : CertTree := (.branch false t175498 [(2,t175499),(8,t175500)])
theorem t140945_ok : checkTreeNode 11 72 11 [5,1,0,3,4,9,10,8,0,2] [] [] t140945 = true := by
  dsimp only [t140945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175498_ok,t175499_ok,t175500_ok]
  decide +kernel
def t140944 : CertTree := (.conflictDup 2 4 4 6)
theorem t140944_ok : checkTreeNode 11 72 11 [5,1,10,3,4,9,0,8,0,2] [] [] t140944 = true := by
  decide +kernel
def t140943 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t140943_ok : checkTreeNode 11 72 11 [5,1,0,3,4,9,0,8,0,2] [10] [] t140943 = true := by
  decide +kernel
def t140942 : CertTree := (.advance 8 10 t175497)
theorem t140942_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,8,10,9,2] [] [] t140942 = true := by
  dsimp only [t140942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175497_ok]
  decide +kernel
def t140941 : CertTree := (.advance 8 10 t175496)
theorem t140941_ok : checkTreeNode 11 72 11 [5,1,0,3,4,10,8,0,9,2] [] [] t140941 = true := by
  dsimp only [t140941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175496_ok]
  decide +kernel
def t140940 : CertTree := (.conflictDup 1 3 8 10)
theorem t140940_ok : checkTreeNode 11 72 11 [5,1,10,3,4,0,8,0,9,2] [] [] t140940 = true := by
  decide +kernel
def t140939 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t140939_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,8,0,9,2] [10] [] t140939 = true := by
  decide +kernel
def t140938 : CertTree := (.branch false t175493 [(2,t175494),(5,t175495)])
theorem t140938_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,8,9,10,2] [] [] t140938 = true := by
  dsimp only [t140938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175493_ok,t175494_ok,t175495_ok]
  decide +kernel
def t140937 : CertTree := (.conflictDup 3 6 6 8)
theorem t140937_ok : checkTreeNode 11 72 11 [5,1,0,3,4,10,8,9,0,2] [] [] t140937 = true := by
  decide +kernel
def t140936 : CertTree := (.conflictDup 2 5 6 8)
theorem t140936_ok : checkTreeNode 11 72 11 [5,1,10,3,4,0,8,9,0,2] [] [] t140936 = true := by
  decide +kernel
def t140935 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t140935_ok : checkTreeNode 11 72 11 [5,1,0,3,4,0,8,9,0,2] [10] [] t140935 = true := by
  decide +kernel
def t140934 : CertTree := (.branch false t175490 [(2,t175491),(7,t175492)])
theorem t140934_ok : checkTreeNode 11 72 11 [5,1,0,3,4,9,8,0,10,2] [] [] t140934 = true := by
  dsimp only [t140934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175490_ok,t175491_ok,t175492_ok]
  decide +kernel
def t140933 : CertTree := (.branch false t175487 [(2,t175488),(8,t175489)])
theorem t140933_ok : checkTreeNode 11 72 11 [5,1,0,3,4,9,8,10,0,2] [] [] t140933 = true := by
  dsimp only [t140933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175487_ok,t175488_ok,t175489_ok]
  decide +kernel
def t140932 : CertTree := (.conflictDup 2 5 5 7)
theorem t140932_ok : checkTreeNode 11 72 11 [5,1,10,3,4,9,8,0,0,2] [] [] t140932 = true := by
  decide +kernel
def t140931 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t140931_ok : checkTreeNode 11 72 11 [5,1,0,3,4,9,8,0,0,2] [10] [] t140931 = true := by
  decide +kernel
def t140930 : CertTree := (.advance 8 10 t175486)
theorem t140930_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,0,10,9,2] [] [] t140930 = true := by
  dsimp only [t140930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175486_ok]
  decide +kernel
def t140929 : CertTree := (.advance 8 10 t175485)
theorem t140929_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,10,0,9,2] [] [] t140929 = true := by
  dsimp only [t140929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175485_ok]
  decide +kernel
def t140928 : CertTree := (.conflictDup 1 3 8 10)
theorem t140928_ok : checkTreeNode 11 72 11 [5,1,10,3,4,8,0,0,9,2] [] [] t140928 = true := by
  decide +kernel
def t140927 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t140927_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,0,0,9,2] [10] [] t140927 = true := by
  decide +kernel
def t140926 : CertTree := (.conflictDup 4 6 8 10)
theorem t140926_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,0,9,10,2] [] [] t140926 = true := by
  decide +kernel
def t140925 : CertTree := (.branch false t175482 [(2,t175483),(8,t175484)])
theorem t140925_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,10,9,0,2] [] [] t140925 = true := by
  dsimp only [t140925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175482_ok,t175483_ok,t175484_ok]
  decide +kernel
def t140924 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t140924_ok : checkTreeNode 11 72 11 [5,1,10,3,4,8,0,9,0,2] [] [] t140924 = true := by
  decide +kernel
def t140923 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t140923_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,0,9,0,2] [10] [] t140923 = true := by
  decide +kernel
def t140922 : CertTree := (.conflictDup 4 6 8 10)
theorem t140922_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,9,0,10,2] [] [] t140922 = true := by
  decide +kernel
def t140921 : CertTree := (.dual 11 [(1,p 0x54a4a0524e34618828c2)] [])
theorem t140921_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,9,10,0,2] [] [] t140921 = true := by
  decide +kernel
def t140920 : CertTree := (.conflictDup 2 5 5 7)
theorem t140920_ok : checkTreeNode 11 72 11 [5,1,10,3,4,8,9,0,0,2] [] [] t140920 = true := by
  decide +kernel
def t140919 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t140919_ok : checkTreeNode 11 72 11 [5,1,0,3,4,8,9,0,0,2] [10] [] t140919 = true := by
  decide +kernel
def t139246 : CertTree := (.conflictDup 5 7 7 9)
theorem t139246_ok : checkTreeNode 11 72 11 [7,1,0,0,5,9,3,10,2,4] [] [] t139246 = true := by
  decide +kernel
def t139245 : CertTree := (.branch false t173959 [(2,t173960),(7,t173961)])
theorem t139245_ok : checkTreeNode 11 72 11 [7,1,0,10,5,9,3,0,2,4] [] [] t139245 = true := by
  dsimp only [t139245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173959_ok,t173960_ok,t173961_ok]
  decide +kernel
def t139244 : CertTree := (.advance 1 3 t173958)
theorem t139244_ok : checkTreeNode 11 72 11 [7,1,10,0,5,9,3,0,2,4] [] [] t139244 = true := by
  dsimp only [t139244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173958_ok]
  decide +kernel
def t139243 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139243_ok : checkTreeNode 11 72 11 [7,1,0,0,5,9,3,0,2,4] [10] [] t139243 = true := by
  decide +kernel
def t139242 : CertTree := (.dual 8 [(1,p 0xf18c51220c4),(1,p 0xf18c50e18c4),(1,p 0x1cc60e18c4)] [])
theorem t139242_ok : checkTreeNode 11 72 11 [7,1,0,9,5,0,3,10,2,4] [] [] t139242 = true := by
  decide +kernel
def t139241 : CertTree := (.branch false t173955 [(2,t173956),(7,t173957)])
theorem t139241_ok : checkTreeNode 11 72 11 [7,1,0,9,5,10,3,0,2,4] [] [] t139241 = true := by
  dsimp only [t139241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173955_ok,t173956_ok,t173957_ok]
  decide +kernel
def t139240 : CertTree := (.advance 1 3 t173954)
theorem t139240_ok : checkTreeNode 11 72 11 [7,1,10,9,5,0,3,0,2,4] [] [] t139240 = true := by
  dsimp only [t139240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173954_ok]
  decide +kernel
def t139239 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139239_ok : checkTreeNode 11 72 11 [7,1,0,9,5,0,3,0,2,4] [10] [] t139239 = true := by
  decide +kernel
def t139238 : CertTree := (.branch false t173950 [(3,t173951),(5,t173952),(7,t173953)])
theorem t139238_ok : checkTreeNode 11 72 11 [7,1,9,0,5,0,3,0,2,4] [] [] t139238 = true := by
  dsimp only [t139238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173950_ok,t173951_ok,t173952_ok,t173953_ok]
  decide +kernel
def t139237 : CertTree := (.conflictDup 5 7 7 9)
theorem t139237_ok : checkTreeNode 11 72 11 [7,1,0,5,0,9,3,10,2,4] [] [] t139237 = true := by
  decide +kernel
def t139236 : CertTree := (.branch false t173947 [(2,t173948),(7,t173949)])
theorem t139236_ok : checkTreeNode 11 72 11 [7,1,0,5,10,9,3,0,2,4] [] [] t139236 = true := by
  dsimp only [t139236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173947_ok,t173948_ok,t173949_ok]
  decide +kernel
def t139235 : CertTree := (.advance 1 3 t173946)
theorem t139235_ok : checkTreeNode 11 72 11 [7,1,10,5,0,9,3,0,2,4] [] [] t139235 = true := by
  dsimp only [t139235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173946_ok]
  decide +kernel
def t139234 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139234_ok : checkTreeNode 11 72 11 [7,1,0,5,0,9,3,0,2,4] [10] [] t139234 = true := by
  decide +kernel
def t139233 : CertTree := (.dual 8 [(1,p 0xf18c51220c4),(1,p 0xf18c50e18c4),(1,p 0x1cc60e18c4)] [])
theorem t139233_ok : checkTreeNode 11 72 11 [7,1,0,5,9,0,3,10,2,4] [] [] t139233 = true := by
  decide +kernel
def t139232 : CertTree := (.branch false t173943 [(2,t173944),(7,t173945)])
theorem t139232_ok : checkTreeNode 11 72 11 [7,1,0,5,9,10,3,0,2,4] [] [] t139232 = true := by
  dsimp only [t139232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173943_ok,t173944_ok,t173945_ok]
  decide +kernel
def t139231 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t139231_ok : checkTreeNode 11 72 11 [7,1,10,5,9,0,3,0,2,4] [] [] t139231 = true := by
  decide +kernel
def t139230 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139230_ok : checkTreeNode 11 72 11 [7,1,0,5,9,0,3,0,2,4] [10] [] t139230 = true := by
  decide +kernel
def t101598 : CertTree := (.advance 8 10 t140957)
theorem t101598_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,0,9,8,2] [] [] t101598 = true := by
  dsimp only [t101598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140957_ok]
  decide +kernel
def t101597 : CertTree := (.advance 8 10 t140956)
theorem t101597_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,9,0,8,2] [] [] t101597 = true := by
  dsimp only [t101597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140956_ok]
  decide +kernel
def t101596 : CertTree := (.advance 8 10 t140955)
theorem t101596_ok : checkTreeNode 11 72 10 [5,1,0,3,4,9,0,0,8,2] [] [] t101596 = true := by
  dsimp only [t101596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140955_ok]
  decide +kernel
def t101595 : CertTree := (.conflictDup 1 3 8 10)
theorem t101595_ok : checkTreeNode 11 72 10 [5,1,9,3,4,0,0,0,8,2] [] [] t101595 = true := by
  decide +kernel
def t101594 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t101594_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,0,0,8,2] [9] [] t101594 = true := by
  decide +kernel
def t101593 : CertTree := (.branch false t140951 [(2,t140952),(5,t140953),(6,t140954)])
theorem t101593_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,0,8,9,2] [] [] t101593 = true := by
  dsimp only [t101593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140951_ok,t140952_ok,t140953_ok,t140954_ok]
  decide +kernel
def t101592 : CertTree := (.branch false t140947 [(2,t140948),(5,t140949),(8,t140950)])
theorem t101592_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,9,8,0,2] [] [] t101592 = true := by
  dsimp only [t101592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140947_ok,t140948_ok,t140949_ok,t140950_ok]
  decide +kernel
def t101591 : CertTree := (.branch false t140943 [(2,t140944),(6,t140945),(8,t140946)])
theorem t101591_ok : checkTreeNode 11 72 10 [5,1,0,3,4,9,0,8,0,2] [] [] t101591 = true := by
  dsimp only [t101591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140943_ok,t140944_ok,t140945_ok,t140946_ok]
  decide +kernel
def t101590 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101590_ok : checkTreeNode 11 72 10 [5,1,9,3,4,0,0,8,0,2] [] [] t101590 = true := by
  decide +kernel
def t101589 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t101589_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,0,8,0,2] [9] [] t101589 = true := by
  decide +kernel
def t101588 : CertTree := (.branch false t140939 [(2,t140940),(5,t140941),(7,t140942)])
theorem t101588_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,8,0,9,2] [] [] t101588 = true := by
  dsimp only [t101588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140939_ok,t140940_ok,t140941_ok,t140942_ok]
  decide +kernel
def t101587 : CertTree := (.branch false t140935 [(2,t140936),(5,t140937),(8,t140938)])
theorem t101587_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,8,9,0,2] [] [] t101587 = true := by
  dsimp only [t101587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140935_ok,t140936_ok,t140937_ok,t140938_ok]
  decide +kernel
def t101586 : CertTree := (.branch false t140931 [(2,t140932),(7,t140933),(8,t140934)])
theorem t101586_ok : checkTreeNode 11 72 10 [5,1,0,3,4,9,8,0,0,2] [] [] t101586 = true := by
  dsimp only [t101586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140931_ok,t140932_ok,t140933_ok,t140934_ok]
  decide +kernel
def t101585 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101585_ok : checkTreeNode 11 72 10 [5,1,9,3,4,0,8,0,0,2] [] [] t101585 = true := by
  decide +kernel
def t101584 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101584_ok : checkTreeNode 11 72 10 [5,1,0,3,4,0,8,0,0,2] [9] [] t101584 = true := by
  decide +kernel
def t101583 : CertTree := (.branch false t140927 [(2,t140928),(6,t140929),(7,t140930)])
theorem t101583_ok : checkTreeNode 11 72 10 [5,1,0,3,4,8,0,0,9,2] [] [] t101583 = true := by
  dsimp only [t101583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140927_ok,t140928_ok,t140929_ok,t140930_ok]
  decide +kernel
def t101582 : CertTree := (.branch false t140923 [(2,t140924),(6,t140925),(8,t140926)])
theorem t101582_ok : checkTreeNode 11 72 10 [5,1,0,3,4,8,0,9,0,2] [] [] t101582 = true := by
  dsimp only [t101582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140923_ok,t140924_ok,t140925_ok,t140926_ok]
  decide +kernel
def t101581 : CertTree := (.branch false t140919 [(2,t140920),(7,t140921),(8,t140922)])
theorem t101581_ok : checkTreeNode 11 72 10 [5,1,0,3,4,8,9,0,0,2] [] [] t101581 = true := by
  dsimp only [t101581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140919_ok,t140920_ok,t140921_ok,t140922_ok]
  decide +kernel
def t101580 : CertTree := (.conflictDup 2 4 4 6)
theorem t101580_ok : checkTreeNode 11 72 10 [5,1,9,3,4,8,0,0,0,2] [] [] t101580 = true := by
  decide +kernel
def t101579 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101579_ok : checkTreeNode 11 72 10 [5,1,0,3,4,8,0,0,0,2] [9] [] t101579 = true := by
  decide +kernel
def t100231 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t100231_ok : checkTreeNode 11 72 10 [7,1,0,0,5,0,3,9,2,4] [] [] t100231 = true := by
  decide +kernel
def t100230 : CertTree := (.branch false t139243 [(2,t139244),(3,t139245),(7,t139246)])
theorem t100230_ok : checkTreeNode 11 72 10 [7,1,0,0,5,9,3,0,2,4] [] [] t100230 = true := by
  dsimp only [t100230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139243_ok,t139244_ok,t139245_ok,t139246_ok]
  decide +kernel
def t100229 : CertTree := (.branch false t139239 [(2,t139240),(5,t139241),(7,t139242)])
theorem t100229_ok : checkTreeNode 11 72 10 [7,1,0,9,5,0,3,0,2,4] [] [] t100229 = true := by
  dsimp only [t100229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139239_ok,t139240_ok,t139241_ok,t139242_ok]
  decide +kernel
def t100228 : CertTree := (.advance 1 3 t139238)
theorem t100228_ok : checkTreeNode 11 72 10 [7,1,9,0,5,0,3,0,2,4] [] [] t100228 = true := by
  dsimp only [t100228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139238_ok]
  decide +kernel
def t100227 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100227_ok : checkTreeNode 11 72 10 [7,1,0,0,5,0,3,0,2,4] [9] [] t100227 = true := by
  decide +kernel
def t100226 : CertTree := (.dual 4 [(1,p 0x3cd14a41220c4),(1,p 0x1a294a)] [])
theorem t100226_ok : checkTreeNode 11 72 10 [7,1,0,5,0,0,3,9,2,4] [] [] t100226 = true := by
  decide +kernel
def t100225 : CertTree := (.branch false t139234 [(2,t139235),(4,t139236),(7,t139237)])
theorem t100225_ok : checkTreeNode 11 72 10 [7,1,0,5,0,9,3,0,2,4] [] [] t100225 = true := by
  dsimp only [t100225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139234_ok,t139235_ok,t139236_ok,t139237_ok]
  decide +kernel
def t100224 : CertTree := (.branch false t139230 [(2,t139231),(5,t139232),(7,t139233)])
theorem t100224_ok : checkTreeNode 11 72 10 [7,1,0,5,9,0,3,0,2,4] [] [] t100224 = true := by
  dsimp only [t100224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139230_ok,t139231_ok,t139232_ok,t139233_ok]
  decide +kernel
def t100223 : CertTree := (.dual 10001 [(1176,p 0x1529071e78c520528c2944),(589,p 0x54941c79a2948),(2353,p 0x318c)] [])
theorem t100223_ok : checkTreeNode 11 72 10 [7,1,9,5,0,0,3,0,2,4] [] [] t100223 = true := by
  decide +kernel
def t100222 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100222_ok : checkTreeNode 11 72 10 [7,1,0,5,0,0,3,0,2,4] [9] [] t100222 = true := by
  decide +kernel
def t62668 : CertTree := (.branch false t101594 [(2,t101595),(5,t101596),(6,t101597),(7,t101598)])
theorem t62668_ok : checkTreeNode 11 72 9 [5,1,0,3,4,0,0,0,8,2] [] [] t62668 = true := by
  dsimp only [t62668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101594_ok,t101595_ok,t101596_ok,t101597_ok,t101598_ok]
  decide +kernel
def t62667 : CertTree := (.branch false t101589 [(2,t101590),(5,t101591),(6,t101592),(8,t101593)])
theorem t62667_ok : checkTreeNode 11 72 9 [5,1,0,3,4,0,0,8,0,2] [] [] t62667 = true := by
  dsimp only [t62667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101589_ok,t101590_ok,t101591_ok,t101592_ok,t101593_ok]
  decide +kernel
def t62666 : CertTree := (.branch false t101584 [(2,t101585),(5,t101586),(7,t101587),(8,t101588)])
theorem t62666_ok : checkTreeNode 11 72 9 [5,1,0,3,4,0,8,0,0,2] [] [] t62666 = true := by
  dsimp only [t62666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101584_ok,t101585_ok,t101586_ok,t101587_ok,t101588_ok]
  decide +kernel
def t62665 : CertTree := (.branch false t101579 [(2,t101580),(6,t101581),(7,t101582),(8,t101583)])
theorem t62665_ok : checkTreeNode 11 72 9 [5,1,0,3,4,8,0,0,0,2] [] [] t62665 = true := by
  dsimp only [t62665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101579_ok,t101580_ok,t101581_ok,t101582_ok,t101583_ok]
  decide +kernel
def t62664 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t62664_ok : checkTreeNode 11 72 9 [5,1,8,3,4,0,0,0,0,2] [] [] t62664 = true := by
  decide +kernel
def t62663 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t62663_ok : checkTreeNode 11 72 9 [5,1,0,3,4,0,0,0,0,2] [8] [] t62663 = true := by
  decide +kernel
def t61867 : CertTree := (.branch false t100227 [(2,t100228),(3,t100229),(5,t100230),(7,t100231)])
theorem t61867_ok : checkTreeNode 11 72 9 [7,1,0,0,5,0,3,0,2,4] [] [] t61867 = true := by
  dsimp only [t61867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100227_ok,t100228_ok,t100229_ok,t100230_ok,t100231_ok]
  decide +kernel
def t61866 : CertTree := (.branch false t100222 [(2,t100223),(4,t100224),(5,t100225),(7,t100226)])
theorem t61866_ok : checkTreeNode 11 72 9 [7,1,0,5,0,0,3,0,2,4] [] [] t61866 = true := by
  dsimp only [t61866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100222_ok,t100223_ok,t100224_ok,t100225_ok,t100226_ok]
  decide +kernel
def t31988 : CertTree := (.branch false t62663 [(2,t62664),(5,t62665),(6,t62666),(7,t62667),(8,t62668)])
theorem t31988_ok : checkTreeNode 11 72 8 [5,1,0,3,4,0,0,0,0,2] [] [] t31988 = true := by
  dsimp only [t31988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62663_ok,t62664_ok,t62665_ok,t62666_ok,t62667_ok,t62668_ok]
  decide +kernel
def t31668 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t31668_ok : checkTreeNode 11 72 8 [0,1,0,0,5,0,3,7,2,4] [] [] t31668 = true := by
  decide +kernel
def t31667 : CertTree := (.dual 25 [(1,p 0x54a41c520c29051e78e310b),(1,p 0x54a41c520c25051e58a3109),(2,p 0x2108123863105)] [])
theorem t31667_ok : checkTreeNode 11 72 8 [0,1,0,0,5,7,3,0,2,4] [] [] t31667 = true := by
  decide +kernel
def t31666 : CertTree := (.dual 8 [(1,p 0x54a41c98e628731058a3109)] [])
theorem t31666_ok : checkTreeNode 11 72 8 [0,1,0,7,5,0,3,0,2,4] [] [] t31666 = true := by
  decide +kernel
def t31665 : CertTree := (.dual 10000 [(128,p 0x54a41ca94628f18830c410b),(1410,p 0x54a41c78e628b14830a4107),(2565,p 0xc6305)] [])
theorem t31665_ok : checkTreeNode 11 72 8 [0,1,7,0,5,0,3,0,2,4] [] [] t31665 = true := by
  decide +kernel
def t31664 : CertTree := (.advance 0 2 t61867)
theorem t31664_ok : checkTreeNode 11 72 8 [7,1,0,0,5,0,3,0,2,4] [] [] t31664 = true := by
  dsimp only [t31664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61867_ok]
  decide +kernel
def t31663 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t31663_ok : checkTreeNode 11 72 8 [0,1,0,0,5,0,3,0,2,4] [7] [] t31663 = true := by
  decide +kernel
def t31662 : CertTree := (.dual 30 [(1,p 0x1544729068a310b),(2,p 0x113c62905883109),(2,p 0xf3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t31662_ok : checkTreeNode 11 72 8 [0,1,0,5,0,0,3,7,2,4] [] [] t31662 = true := by
  decide +kernel
def t31661 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t31661_ok : checkTreeNode 11 72 8 [0,1,0,5,0,7,3,0,2,4] [] [] t31661 = true := by
  decide +kernel
def t31660 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t31660_ok : checkTreeNode 11 72 8 [0,1,0,5,7,0,3,0,2,4] [] [] t31660 = true := by
  decide +kernel
def t31659 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a30a5109),(666,p 0x2a520e44f1ca40a5189),(4667,p 0x3)] [])
theorem t31659_ok : checkTreeNode 11 72 8 [0,1,7,5,0,0,3,0,2,4] [] [] t31659 = true := by
  decide +kernel
def t31658 : CertTree := (.advance 0 2 t61866)
theorem t31658_ok : checkTreeNode 11 72 8 [7,1,0,5,0,0,3,0,2,4] [] [] t31658 = true := by
  dsimp only [t31658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61866_ok]
  decide +kernel
def t31657 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t31657_ok : checkTreeNode 11 72 8 [0,1,0,5,0,0,3,0,2,4] [7] [] t31657 = true := by
  decide +kernel
def t13406 : CertTree := (.dual 10000 [(833,p 0x2a88e628631058a3109),(834,p 0x2268c62863104883105),(2500,p 0x78c6305)] [])
theorem t13406_ok : checkTreeNode 11 72 7 [0,1,0,3,4,0,0,5,6,2] [] [] t13406 = true := by
  decide +kernel
def t13405 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13405_ok : checkTreeNode 11 72 7 [0,1,0,3,4,0,6,5,0,2] [] [] t13405 = true := by
  decide +kernel
def t13404 : CertTree := (.dual 10003 [(748,p 0xa94941528e612728839068c310d),(93,p 0x2a525044739868c310b),(724,p 0xa949405)] [])
theorem t13404_ok : checkTreeNode 11 72 7 [0,1,0,3,4,6,0,5,0,2] [] [] t13404 = true := by
  decide +kernel
def t13403 : CertTree := (.conflictDup 1 3 3 5)
theorem t13403_ok : checkTreeNode 11 72 7 [0,1,6,3,4,0,0,5,0,2] [] [] t13403 = true := by
  decide +kernel
def t13402 : CertTree := (.conflictDup 0 2 3 5)
theorem t13402_ok : checkTreeNode 11 72 7 [6,1,0,3,4,0,0,5,0,2] [] [] t13402 = true := by
  decide +kernel
def t13401 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13401_ok : checkTreeNode 11 72 7 [0,1,0,3,4,0,0,5,0,2] [6] [] t13401 = true := by
  decide +kernel
def t13400 : CertTree := (.advance 3 5 t31988)
theorem t13400_ok : checkTreeNode 11 72 7 [5,1,0,3,4,0,0,0,0,2] [] [] t13400 = true := by
  dsimp only [t13400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31988_ok]
  decide +kernel
def t13287 : CertTree := (.branch false t31663 [(0,t31664),(2,t31665),(3,t31666),(5,t31667),(7,t31668)])
theorem t13287_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,3,0,2,4] [] [] t13287 = true := by
  dsimp only [t13287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31663_ok,t31664_ok,t31665_ok,t31666_ok,t31667_ok,t31668_ok]
  decide +kernel
def t13286 : CertTree := (.branch false t31657 [(0,t31658),(2,t31659),(4,t31660),(5,t31661),(7,t31662)])
theorem t13286_ok : checkTreeNode 11 72 7 [0,1,0,5,0,0,3,0,2,4] [] [] t13286 = true := by
  dsimp only [t13286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31657_ok,t31658_ok,t31659_ok,t31660_ok,t31661_ok,t31662_ok]
  decide +kernel
def t4339 : CertTree := (.conflictDup 3 5 8 10)
theorem t4339_ok : checkTreeNode 11 72 6 [0,1,0,3,4,0,0,0,5,2] [] [] t4339 = true := by
  decide +kernel
def t4338 : CertTree := (.branch false t13401 [(0,t13402),(2,t13403),(5,t13404),(6,t13405),(8,t13406)])
theorem t4338_ok : checkTreeNode 11 72 6 [0,1,0,3,4,0,0,5,0,2] [] [] t4338 = true := by
  dsimp only [t4338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13401_ok,t13402_ok,t13403_ok,t13404_ok,t13405_ok,t13406_ok]
  decide +kernel
def t4337 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t4337_ok : checkTreeNode 11 72 6 [0,1,0,3,4,0,5,0,0,2] [] [] t4337 = true := by
  decide +kernel
def t4336 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4336_ok : checkTreeNode 11 72 6 [0,1,0,3,4,5,0,0,0,2] [] [] t4336 = true := by
  decide +kernel
def t4335 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t4335_ok : checkTreeNode 11 72 6 [0,1,5,3,4,0,0,0,0,2] [] [] t4335 = true := by
  decide +kernel
def t4334 : CertTree := (.advance 0 2 t13400)
theorem t4334_ok : checkTreeNode 11 72 6 [5,1,0,3,4,0,0,0,0,2] [] [] t4334 = true := by
  dsimp only [t4334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13400_ok]
  decide +kernel
def t4333 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731068a310b),(2,p 0x2aaaa88e62863105883109),(2,p 0x1554f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t4333_ok : checkTreeNode 11 72 6 [0,1,0,3,4,0,0,0,0,2] [5] [] t4333 = true := by
  decide +kernel
def t4311 : CertTree := (.dual 30 [(1,p 0x2a89e68a310b),(2,p 0x2279a5883109),(2,p 0x1e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t4311_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,3,5,2,4] [] [] t4311 = true := by
  decide +kernel
def t4310 : CertTree := (.dual 9 [(1,p 0xa94838a41879e4883107),(2,p 0x5923863105),(1,p 0x5884205)] [])
theorem t4310_ok : checkTreeNode 11 72 6 [0,1,0,0,0,5,3,0,2,4] [] [] t4310 = true := by
  decide +kernel
def t4309 : CertTree := (.advance 8 10 t13287)
theorem t4309_ok : checkTreeNode 11 72 6 [0,1,0,0,5,0,3,0,2,4] [] [] t4309 = true := by
  dsimp only [t4309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13287_ok]
  decide +kernel
def t4308 : CertTree := (.advance 8 10 t13286)
theorem t4308_ok : checkTreeNode 11 72 6 [0,1,0,5,0,0,3,0,2,4] [] [] t4308 = true := by
  dsimp only [t4308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13286_ok]
  decide +kernel
def t4307 : CertTree := (.conflictDup 1 3 8 10)
theorem t4307_ok : checkTreeNode 11 72 6 [0,1,5,0,0,0,3,0,2,4] [] [] t4307 = true := by
  decide +kernel
def t4306 : CertTree := (.conflictDup 0 2 8 10)
theorem t4306_ok : checkTreeNode 11 72 6 [5,1,0,0,0,0,3,0,2,4] [] [] t4306 = true := by
  decide +kernel
def t4305 : CertTree := (.dual 30 [(1,p 0x1529072a89e68a310b),(2,p 0x1529072279a5883109),(2,p 0x29081e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t4305_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,3,0,2,4] [5] [] t4305 = true := by
  decide +kernel
def t1091 : CertTree := (.branch false t4333 [(0,t4334),(2,t4335),(5,t4336),(6,t4337),(7,t4338),(8,t4339)])
theorem t1091_ok : checkTreeNode 11 72 5 [0,1,0,3,4,0,0,0,0,2] [] [] t1091 = true := by
  dsimp only [t1091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4333_ok,t4334_ok,t4335_ok,t4336_ok,t4337_ok,t4338_ok,t4339_ok]
  decide +kernel
def t1090 : CertTree := (.dual 9999 [(833,p 0x2aaaa99e314818a30a5109),(417,p 0x1555344d18a40c5189),(208,p 0x155513cd14a40a5189),(209,p 0xa4a478c6303),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1090_ok : checkTreeNode 11 72 5 [0,1,4,3,0,0,0,0,0,2] [] [] t1090 = true := by
  decide +kernel
def t1088 : CertTree := (.dual 30 [(1,p 0x55555544729068a310b),(2,p 0x5555513c62905883109),(2,p 0x5553cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t1088_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,0,0,2] [4] [] t1088 = true := by
  decide +kernel
def t1085 : CertTree := (.dual 9 [(1,p 0xaa269a4883107),(1,p 0x89a6963863105),(1,p 0x79a5923863105),(1,p 0x1a5884205)] [])
theorem t1085_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,0,4,2,3] [] [] t1085 = true := by
  decide +kernel
def t1080 : CertTree := (.conflictDup 1 3 8 10)
theorem t1080_ok : checkTreeNode 11 72 5 [0,1,4,0,0,0,0,0,2,3] [] [] t1080 = true := by
  decide +kernel
def t1079 : CertTree := (.conflictDup 0 2 8 10)
theorem t1079_ok : checkTreeNode 11 72 5 [4,1,0,0,0,0,0,0,2,3] [] [] t1079 = true := by
  decide +kernel
def t1078 : CertTree := (.dual 30 [(1,p 0x2aaaa89e68a310b),(2,p 0x2aaa279a5883109),(2,p 0x2a79e6963863107),(1,p 0x79a5884205),(9,p 0x3)] [])
theorem t1078_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,0,0,2,3] [4] [] t1078 = true := by
  decide +kernel
def t1077 : CertTree := (.branch false t4305 [(0,t4306),(2,t4307),(3,t4308),(4,t4309),(5,t4310),(7,t4311)])
theorem t1077_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,3,0,2,4] [] [] t1077 = true := by
  dsimp only [t1077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4305_ok,t4306_ok,t4307_ok,t4308_ok,t4309_ok,t4310_ok,t4311_ok]
  decide +kernel
end Pure11L72
