import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218554 : CertTree := (.conflictDup 2 6 6 9)
theorem t218554_ok : checkTreeNode 11 72 14 [2,0,5,1,10,9,13,8,4,3] [] [] t218554 = true := by
  decide +kernel
def t218553 : CertTree := (.conflictDup 0 2 7 10)
theorem t218553_ok : checkTreeNode 11 72 14 [2,13,5,1,10,9,0,8,4,3] [] [] t218553 = true := by
  decide +kernel
def t218552 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t218552_ok : checkTreeNode 11 72 14 [2,0,5,1,10,9,0,8,4,3] [13] [] t218552 = true := by
  decide +kernel
def t218544 : CertTree := (.conflictDup 4 7 7 10)
theorem t218544_ok : checkTreeNode 11 72 14 [2,7,0,1,11,6,4,13,5,3] [] [] t218544 = true := by
  decide +kernel
def t218543 : CertTree := (.conflictDup 1 4 4 7)
theorem t218543_ok : checkTreeNode 11 72 14 [2,7,13,1,11,6,4,0,5,3] [] [] t218543 = true := by
  decide +kernel
def t218542 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218542_ok : checkTreeNode 11 72 14 [2,7,0,1,11,6,4,0,5,3] [13] [] t218542 = true := by
  decide +kernel
def t218541 : CertTree := (.conflictDup 0 4 7 10)
theorem t218541_ok : checkTreeNode 11 72 14 [2,7,11,1,0,6,4,13,5,3] [] [] t218541 = true := by
  decide +kernel
def t218540 : CertTree := (.conflictDup 1 4 4 6)
theorem t218540_ok : checkTreeNode 11 72 14 [2,7,11,1,13,6,4,0,5,3] [] [] t218540 = true := by
  decide +kernel
def t218539 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t218539_ok : checkTreeNode 11 72 14 [2,7,11,1,0,6,4,0,5,3] [13] [] t218539 = true := by
  decide +kernel
def t204432 : CertTree := (.branch false t218552 [(1,t218553),(6,t218554)])
theorem t204432_ok : checkTreeNode 11 72 13 [2,0,5,1,10,9,0,8,4,3] [] [] t204432 = true := by
  dsimp only [t204432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218552_ok,t218553_ok,t218554_ok]
  decide +kernel
def t204431 : CertTree := (.conflictDup 5 7 7 10)
theorem t204431_ok : checkTreeNode 11 72 13 [2,0,5,1,9,11,8,12,4,3] [] [] t204431 = true := by
  decide +kernel
def t204430 : CertTree := (.conflictDup 0 3 5 7)
theorem t204430_ok : checkTreeNode 11 72 13 [2,12,5,1,9,11,8,0,4,3] [] [] t204430 = true := by
  decide +kernel
def t204429 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t204429_ok : checkTreeNode 11 72 13 [2,0,5,1,9,11,8,0,4,3] [12] [] t204429 = true := by
  decide +kernel
def t204428 : CertTree := (.conflictDup 5 7 7 10)
theorem t204428_ok : checkTreeNode 11 72 13 [2,0,5,1,9,8,11,12,4,3] [] [] t204428 = true := by
  decide +kernel
def t204427 : CertTree := (.conflictDup 0 3 5 7)
theorem t204427_ok : checkTreeNode 11 72 13 [2,12,5,1,9,8,11,0,4,3] [] [] t204427 = true := by
  decide +kernel
def t204426 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t204426_ok : checkTreeNode 11 72 13 [2,0,5,1,9,8,11,0,4,3] [12] [] t204426 = true := by
  decide +kernel
def t204411 : CertTree := (.conflictDup 3 6 7 10)
theorem t204411_ok : checkTreeNode 11 72 13 [2,7,0,1,12,6,4,11,5,3] [] [] t204411 = true := by
  decide +kernel
def t204410 : CertTree := (.conflictDup 1 3 7 10)
theorem t204410_ok : checkTreeNode 11 72 13 [2,7,12,1,0,6,4,11,5,3] [] [] t204410 = true := by
  decide +kernel
def t204409 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204409_ok : checkTreeNode 11 72 13 [2,7,0,1,0,6,4,11,5,3] [12] [] t204409 = true := by
  decide +kernel
def t204408 : CertTree := (.branch false t218542 [(2,t218543),(7,t218544)])
theorem t204408_ok : checkTreeNode 11 72 13 [2,7,0,1,11,6,4,0,5,3] [] [] t204408 = true := by
  dsimp only [t204408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218542_ok,t218543_ok,t218544_ok]
  decide +kernel
def t204407 : CertTree := (.branch false t218539 [(4,t218540),(7,t218541)])
theorem t204407_ok : checkTreeNode 11 72 13 [2,7,11,1,0,6,4,0,5,3] [] [] t204407 = true := by
  dsimp only [t204407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218539_ok,t218540_ok,t218541_ok]
  decide +kernel
def t204406 : CertTree := (.conflictDup 4 6 7 10)
theorem t204406_ok : checkTreeNode 11 72 13 [2,9,0,1,6,12,4,10,5,3] [] [] t204406 = true := by
  decide +kernel
def t204405 : CertTree := (.conflictDup 1 4 6 10)
theorem t204405_ok : checkTreeNode 11 72 13 [2,9,12,1,6,0,4,10,5,3] [] [] t204405 = true := by
  decide +kernel
def t204404 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t204404_ok : checkTreeNode 11 72 13 [2,9,0,1,6,0,4,10,5,3] [12] [] t204404 = true := by
  decide +kernel
def t204403 : CertTree := (.conflictDup 4 7 7 10)
theorem t204403_ok : checkTreeNode 11 72 13 [2,9,0,1,6,10,4,12,5,3] [] [] t204403 = true := by
  decide +kernel
def t204402 : CertTree := (.conflictDup 1 3 3 7)
theorem t204402_ok : checkTreeNode 11 72 13 [2,9,12,1,6,10,4,0,5,3] [] [] t204402 = true := by
  decide +kernel
def t204401 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204401_ok : checkTreeNode 11 72 13 [2,9,0,1,6,10,4,0,5,3] [12] [] t204401 = true := by
  decide +kernel
def t204400 : CertTree := (.conflictDup 0 3 7 9)
theorem t204400_ok : checkTreeNode 11 72 13 [2,9,6,1,0,10,4,12,5,3] [] [] t204400 = true := by
  decide +kernel
def t204399 : CertTree := (.dual 10002 [(1667,p 0x2a520e)] [])
theorem t204399_ok : checkTreeNode 11 72 13 [2,9,6,1,12,10,4,0,5,3] [] [] t204399 = true := by
  decide +kernel
def t204398 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204398_ok : checkTreeNode 11 72 13 [2,9,6,1,0,10,4,0,5,3] [12] [] t204398 = true := by
  decide +kernel
def t179019 : CertTree := (.conflictDup 3 5 7 9)
theorem t179019_ok : checkTreeNode 11 72 12 [2,0,5,1,11,10,9,8,4,3] [] [] t179019 = true := by
  decide +kernel
def t179018 : CertTree := (.conflictDup 1 4 6 8)
theorem t179018_ok : checkTreeNode 11 72 12 [2,11,5,1,0,10,9,8,4,3] [] [] t179018 = true := by
  decide +kernel
def t179017 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t179017_ok : checkTreeNode 11 72 12 [2,0,5,1,0,10,9,8,4,3] [11] [] t179017 = true := by
  decide +kernel
def t179016 : CertTree := (.conflictDup 3 5 7 9)
theorem t179016_ok : checkTreeNode 11 72 12 [2,0,5,1,11,9,10,8,4,3] [] [] t179016 = true := by
  decide +kernel
def t179015 : CertTree := (.conflictDup 0 3 6 8)
theorem t179015_ok : checkTreeNode 11 72 12 [2,11,5,1,0,9,10,8,4,3] [] [] t179015 = true := by
  decide +kernel
def t179014 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t179014_ok : checkTreeNode 11 72 12 [2,0,5,1,0,9,10,8,4,3] [11] [] t179014 = true := by
  decide +kernel
def t179013 : CertTree := (.advance 7 9 t204432)
theorem t179013_ok : checkTreeNode 11 72 12 [2,0,5,1,10,9,0,8,4,3] [] [] t179013 = true := by
  dsimp only [t179013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204432_ok]
  decide +kernel
def t179012 : CertTree := (.conflictDup 4 6 6 9)
theorem t179012_ok : checkTreeNode 11 72 12 [2,0,5,1,11,10,8,9,4,3] [] [] t179012 = true := by
  decide +kernel
def t179011 : CertTree := (.conflictDup 1 3 7 10)
theorem t179011_ok : checkTreeNode 11 72 12 [2,11,5,1,0,10,8,9,4,3] [] [] t179011 = true := by
  decide +kernel
def t179010 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t179010_ok : checkTreeNode 11 72 12 [2,0,5,1,0,10,8,9,4,3] [11] [] t179010 = true := by
  decide +kernel
def t179009 : CertTree := (.conflictDup 2 5 7 9)
theorem t179009_ok : checkTreeNode 11 72 12 [2,0,5,1,9,0,8,11,4,3] [] [] t179009 = true := by
  decide +kernel
def t179008 : CertTree := (.branch false t204429 [(1,t204430),(7,t204431)])
theorem t179008_ok : checkTreeNode 11 72 12 [2,0,5,1,9,11,8,0,4,3] [] [] t179008 = true := by
  dsimp only [t179008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204429_ok,t204430_ok,t204431_ok]
  decide +kernel
def t179007 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t179007_ok : checkTreeNode 11 72 12 [2,11,5,1,9,0,8,0,4,3] [] [] t179007 = true := by
  decide +kernel
def t179006 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t179006_ok : checkTreeNode 11 72 12 [2,0,5,1,9,0,8,0,4,3] [11] [] t179006 = true := by
  decide +kernel
def t179005 : CertTree := (.conflictDup 4 6 6 8)
theorem t179005_ok : checkTreeNode 11 72 12 [2,0,5,1,11,8,10,9,4,3] [] [] t179005 = true := by
  decide +kernel
def t179004 : CertTree := (.conflictDup 1 3 7 10)
theorem t179004_ok : checkTreeNode 11 72 12 [2,11,5,1,0,8,10,9,4,3] [] [] t179004 = true := by
  decide +kernel
def t179003 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t179003_ok : checkTreeNode 11 72 12 [2,0,5,1,0,8,10,9,4,3] [11] [] t179003 = true := by
  decide +kernel
def t179002 : CertTree := (.conflictDup 3 6 7 10)
theorem t179002_ok : checkTreeNode 11 72 12 [2,0,5,1,9,8,0,11,4,3] [] [] t179002 = true := by
  decide +kernel
def t179001 : CertTree := (.branch false t204426 [(1,t204427),(7,t204428)])
theorem t179001_ok : checkTreeNode 11 72 12 [2,0,5,1,9,8,11,0,4,3] [] [] t179001 = true := by
  dsimp only [t179001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204426_ok,t204427_ok,t204428_ok]
  decide +kernel
def t179000 : CertTree := (.conflictDup 1 4 4 6)
theorem t179000_ok : checkTreeNode 11 72 12 [2,11,5,1,9,8,0,0,4,3] [] [] t179000 = true := by
  decide +kernel
def t178999 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t178999_ok : checkTreeNode 11 72 12 [2,0,5,1,9,8,0,0,4,3] [11] [] t178999 = true := by
  decide +kernel
def t178974 : CertTree := (.branch false t204409 [(2,t204410),(4,t204411)])
theorem t178974_ok : checkTreeNode 11 72 12 [2,7,0,1,0,6,4,11,5,3] [] [] t178974 = true := by
  dsimp only [t178974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204409_ok,t204410_ok,t204411_ok]
  decide +kernel
def t178973 : CertTree := (.advance 3 5 t204408)
theorem t178973_ok : checkTreeNode 11 72 12 [2,7,0,1,11,6,4,0,5,3] [] [] t178973 = true := by
  dsimp only [t178973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204408_ok]
  decide +kernel
def t178972 : CertTree := (.advance 2 4 t204407)
theorem t178972_ok : checkTreeNode 11 72 12 [2,7,11,1,0,6,4,0,5,3] [] [] t178972 = true := by
  dsimp only [t178972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204407_ok]
  decide +kernel
def t178971 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178971_ok : checkTreeNode 11 72 12 [2,7,0,1,0,6,4,0,5,3] [11] [] t178971 = true := by
  decide +kernel
def t178970 : CertTree := (.conflictDup 4 6 7 10)
theorem t178970_ok : checkTreeNode 11 72 12 [2,10,0,1,6,11,4,9,5,3] [] [] t178970 = true := by
  decide +kernel
def t178969 : CertTree := (.conflictDup 1 3 6 10)
theorem t178969_ok : checkTreeNode 11 72 12 [2,10,11,1,6,0,4,9,5,3] [] [] t178969 = true := by
  decide +kernel
def t178968 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178968_ok : checkTreeNode 11 72 12 [2,10,0,1,6,0,4,9,5,3] [11] [] t178968 = true := by
  decide +kernel
def t178967 : CertTree := (.conflictDup 4 7 7 10)
theorem t178967_ok : checkTreeNode 11 72 12 [2,10,0,1,6,9,4,11,5,3] [] [] t178967 = true := by
  decide +kernel
def t178966 : CertTree := (.conflictDup 0 2 2 4)
theorem t178966_ok : checkTreeNode 11 72 12 [2,10,11,1,6,9,4,0,5,3] [] [] t178966 = true := by
  decide +kernel
def t178965 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178965_ok : checkTreeNode 11 72 12 [2,10,0,1,6,9,4,0,5,3] [11] [] t178965 = true := by
  decide +kernel
def t178964 : CertTree := (.conflictDup 2 5 7 9)
theorem t178964_ok : checkTreeNode 11 72 12 [2,0,9,1,6,0,4,11,5,3] [] [] t178964 = true := by
  decide +kernel
def t178963 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t178963_ok : checkTreeNode 11 72 12 [2,0,9,1,6,11,4,0,5,3] [] [] t178963 = true := by
  decide +kernel
def t178962 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178962_ok : checkTreeNode 11 72 12 [2,11,9,1,6,0,4,0,5,3] [] [] t178962 = true := by
  decide +kernel
def t178961 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t178961_ok : checkTreeNode 11 72 12 [2,0,9,1,6,0,4,0,5,3] [11] [] t178961 = true := by
  decide +kernel
def t178960 : CertTree := (.branch false t204404 [(2,t204405),(5,t204406)])
theorem t178960_ok : checkTreeNode 11 72 12 [2,9,0,1,6,0,4,10,5,3] [] [] t178960 = true := by
  dsimp only [t178960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204404_ok,t204405_ok,t204406_ok]
  decide +kernel
def t178959 : CertTree := (.branch false t204401 [(2,t204402),(7,t204403)])
theorem t178959_ok : checkTreeNode 11 72 12 [2,9,0,1,6,10,4,0,5,3] [] [] t178959 = true := by
  dsimp only [t178959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204401_ok,t204402_ok,t204403_ok]
  decide +kernel
def t178958 : CertTree := (.conflictDup 0 4 7 10)
theorem t178958_ok : checkTreeNode 11 72 12 [2,10,6,1,0,9,4,11,5,3] [] [] t178958 = true := by
  decide +kernel
def t178957 : CertTree := (.conflictDup 0 2 3 5)
theorem t178957_ok : checkTreeNode 11 72 12 [2,10,6,1,11,9,4,0,5,3] [] [] t178957 = true := by
  decide +kernel
def t178956 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t178956_ok : checkTreeNode 11 72 12 [2,10,6,1,0,9,4,0,5,3] [11] [] t178956 = true := by
  decide +kernel
def t178955 : CertTree := (.conflictDup 2 5 7 9)
theorem t178955_ok : checkTreeNode 11 72 12 [2,0,6,1,9,0,4,11,5,3] [] [] t178955 = true := by
  decide +kernel
def t178954 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t178954_ok : checkTreeNode 11 72 12 [2,0,6,1,9,11,4,0,5,3] [] [] t178954 = true := by
  decide +kernel
def t178953 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178953_ok : checkTreeNode 11 72 12 [2,11,6,1,9,0,4,0,5,3] [] [] t178953 = true := by
  decide +kernel
def t178952 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t178952_ok : checkTreeNode 11 72 12 [2,0,6,1,9,0,4,0,5,3] [11] [] t178952 = true := by
  decide +kernel
def t178951 : CertTree := (.branch false t204398 [(4,t204399),(7,t204400)])
theorem t178951_ok : checkTreeNode 11 72 12 [2,9,6,1,0,10,4,0,5,3] [] [] t178951 = true := by
  dsimp only [t178951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204398_ok,t204399_ok,t204400_ok]
  decide +kernel
def t145200 : CertTree := (.branch false t179017 [(1,t179018),(4,t179019)])
theorem t145200_ok : checkTreeNode 11 72 11 [2,0,5,1,0,10,9,8,4,3] [] [] t145200 = true := by
  dsimp only [t145200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179017_ok,t179018_ok,t179019_ok]
  decide +kernel
def t145199 : CertTree := (.dual 10002 [(1667,p 0x1e318a18c4122082),(3333,p 0x318c)] [])
theorem t145199_ok : checkTreeNode 11 72 11 [2,0,5,1,10,0,9,8,4,3] [] [] t145199 = true := by
  decide +kernel
def t145198 : CertTree := (.conflictDup 1 3 7 10)
theorem t145198_ok : checkTreeNode 11 72 11 [2,10,5,1,0,0,9,8,4,3] [] [] t145198 = true := by
  decide +kernel
def t145197 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t145197_ok : checkTreeNode 11 72 11 [2,0,5,1,0,0,9,8,4,3] [10] [] t145197 = true := by
  decide +kernel
def t145196 : CertTree := (.branch false t179014 [(1,t179015),(4,t179016)])
theorem t145196_ok : checkTreeNode 11 72 11 [2,0,5,1,0,9,10,8,4,3] [] [] t145196 = true := by
  dsimp only [t145196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179014_ok,t179015_ok,t179016_ok]
  decide +kernel
def t145195 : CertTree := (.advance 3 5 t179013)
theorem t145195_ok : checkTreeNode 11 72 11 [2,0,5,1,10,9,0,8,4,3] [] [] t145195 = true := by
  dsimp only [t145195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179013_ok]
  decide +kernel
def t145194 : CertTree := (.conflictDup 1 3 7 10)
theorem t145194_ok : checkTreeNode 11 72 11 [2,10,5,1,0,9,0,8,4,3] [] [] t145194 = true := by
  decide +kernel
def t145193 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t145193_ok : checkTreeNode 11 72 11 [2,0,5,1,0,9,0,8,4,3] [10] [] t145193 = true := by
  decide +kernel
def t145192 : CertTree := (.branch false t179010 [(1,t179011),(4,t179012)])
theorem t145192_ok : checkTreeNode 11 72 11 [2,0,5,1,0,10,8,9,4,3] [] [] t145192 = true := by
  dsimp only [t145192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179010_ok,t179011_ok,t179012_ok]
  decide +kernel
def t145191 : CertTree := (.conflictDup 2 5 7 10)
theorem t145191_ok : checkTreeNode 11 72 11 [2,0,5,1,10,0,8,9,4,3] [] [] t145191 = true := by
  decide +kernel
def t145190 : CertTree := (.conflictDup 1 4 7 10)
theorem t145190_ok : checkTreeNode 11 72 11 [2,10,5,1,0,0,8,9,4,3] [] [] t145190 = true := by
  decide +kernel
def t145189 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t145189_ok : checkTreeNode 11 72 11 [2,0,5,1,0,0,8,9,4,3] [10] [] t145189 = true := by
  decide +kernel
def t145188 : CertTree := (.conflictDup 5 7 7 10)
theorem t145188_ok : checkTreeNode 11 72 11 [2,0,5,1,0,9,8,10,4,3] [] [] t145188 = true := by
  decide +kernel
def t145187 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t145187_ok : checkTreeNode 11 72 11 [2,0,5,1,10,9,8,0,4,3] [] [] t145187 = true := by
  decide +kernel
def t145186 : CertTree := (.conflictDup 0 3 5 7)
theorem t145186_ok : checkTreeNode 11 72 11 [2,10,5,1,0,9,8,0,4,3] [] [] t145186 = true := by
  decide +kernel
def t145185 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145185_ok : checkTreeNode 11 72 11 [2,0,5,1,0,9,8,0,4,3] [10] [] t145185 = true := by
  decide +kernel
def t145184 : CertTree := (.branch false t179006 [(1,t179007),(5,t179008),(7,t179009)])
theorem t145184_ok : checkTreeNode 11 72 11 [2,0,5,1,9,0,8,0,4,3] [] [] t145184 = true := by
  dsimp only [t145184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179006_ok,t179007_ok,t179008_ok,t179009_ok]
  decide +kernel
def t145183 : CertTree := (.branch false t179003 [(1,t179004),(4,t179005)])
theorem t145183_ok : checkTreeNode 11 72 11 [2,0,5,1,0,8,10,9,4,3] [] [] t145183 = true := by
  dsimp only [t145183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179003_ok,t179004_ok,t179005_ok]
  decide +kernel
def t145182 : CertTree := (.conflictDup 2 5 7 10)
theorem t145182_ok : checkTreeNode 11 72 11 [2,0,5,1,10,8,0,9,4,3] [] [] t145182 = true := by
  decide +kernel
def t145181 : CertTree := (.conflictDup 1 4 7 10)
theorem t145181_ok : checkTreeNode 11 72 11 [2,10,5,1,0,8,0,9,4,3] [] [] t145181 = true := by
  decide +kernel
def t145180 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t145180_ok : checkTreeNode 11 72 11 [2,0,5,1,0,8,0,9,4,3] [10] [] t145180 = true := by
  decide +kernel
def t145179 : CertTree := (.conflictDup 5 7 7 10)
theorem t145179_ok : checkTreeNode 11 72 11 [2,0,5,1,0,8,9,10,4,3] [] [] t145179 = true := by
  decide +kernel
def t145178 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t145178_ok : checkTreeNode 11 72 11 [2,0,5,1,10,8,9,0,4,3] [] [] t145178 = true := by
  decide +kernel
def t145177 : CertTree := (.conflictDup 0 3 5 7)
theorem t145177_ok : checkTreeNode 11 72 11 [2,10,5,1,0,8,9,0,4,3] [] [] t145177 = true := by
  decide +kernel
def t145176 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145176_ok : checkTreeNode 11 72 11 [2,0,5,1,0,8,9,0,4,3] [10] [] t145176 = true := by
  decide +kernel
def t145175 : CertTree := (.branch false t178999 [(1,t179000),(6,t179001),(7,t179002)])
theorem t145175_ok : checkTreeNode 11 72 11 [2,0,5,1,9,8,0,0,4,3] [] [] t145175 = true := by
  dsimp only [t145175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178999_ok,t179000_ok,t179001_ok,t179002_ok]
  decide +kernel
def t145144 : CertTree := (.branch false t178971 [(2,t178972),(4,t178973),(7,t178974)])
theorem t145144_ok : checkTreeNode 11 72 11 [2,7,0,1,0,6,4,0,5,3] [] [] t145144 = true := by
  dsimp only [t145144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178971_ok,t178972_ok,t178973_ok,t178974_ok]
  decide +kernel
def t145143 : CertTree := (.conflictDup 3 6 7 10)
theorem t145143_ok : checkTreeNode 11 72 11 [2,0,0,1,6,10,4,9,5,3] [] [] t145143 = true := by
  decide +kernel
def t145142 : CertTree := (.conflictDup 2 5 7 10)
theorem t145142_ok : checkTreeNode 11 72 11 [2,0,10,1,6,0,4,9,5,3] [] [] t145142 = true := by
  decide +kernel
def t145141 : CertTree := (.branch false t178968 [(2,t178969),(5,t178970)])
theorem t145141_ok : checkTreeNode 11 72 11 [2,10,0,1,6,0,4,9,5,3] [] [] t145141 = true := by
  dsimp only [t145141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178968_ok,t178969_ok,t178970_ok]
  decide +kernel
def t145140 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t145140_ok : checkTreeNode 11 72 11 [2,0,0,1,6,0,4,9,5,3] [10] [] t145140 = true := by
  decide +kernel
def t145139 : CertTree := (.conflictDup 4 6 7 9)
theorem t145139_ok : checkTreeNode 11 72 11 [2,0,0,1,6,9,4,10,5,3] [] [] t145139 = true := by
  decide +kernel
def t145138 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145138_ok : checkTreeNode 11 72 11 [2,0,10,1,6,9,4,0,5,3] [] [] t145138 = true := by
  decide +kernel
def t145137 : CertTree := (.branch false t178965 [(2,t178966),(7,t178967)])
theorem t145137_ok : checkTreeNode 11 72 11 [2,10,0,1,6,9,4,0,5,3] [] [] t145137 = true := by
  dsimp only [t145137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178965_ok,t178966_ok,t178967_ok]
  decide +kernel
def t145136 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t145136_ok : checkTreeNode 11 72 11 [2,0,0,1,6,9,4,0,5,3] [10] [] t145136 = true := by
  decide +kernel
def t145135 : CertTree := (.branch false t178961 [(1,t178962),(5,t178963),(7,t178964)])
theorem t145135_ok : checkTreeNode 11 72 11 [2,0,9,1,6,0,4,0,5,3] [] [] t145135 = true := by
  dsimp only [t145135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178961_ok,t178962_ok,t178963_ok,t178964_ok]
  decide +kernel
def t145134 : CertTree := (.advance 0 2 t178960)
theorem t145134_ok : checkTreeNode 11 72 11 [2,9,0,1,6,0,4,10,5,3] [] [] t145134 = true := by
  dsimp only [t145134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178960_ok]
  decide +kernel
def t145133 : CertTree := (.advance 0 2 t178959)
theorem t145133_ok : checkTreeNode 11 72 11 [2,9,0,1,6,10,4,0,5,3] [] [] t145133 = true := by
  dsimp only [t145133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178959_ok]
  decide +kernel
def t145132 : CertTree := (.conflictDup 0 2 2 4)
theorem t145132_ok : checkTreeNode 11 72 11 [2,9,10,1,6,0,4,0,5,3] [] [] t145132 = true := by
  decide +kernel
def t145131 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145131_ok : checkTreeNode 11 72 11 [2,9,0,1,6,0,4,0,5,3] [10] [] t145131 = true := by
  decide +kernel
def t145130 : CertTree := (.conflictDup 5 7 7 9)
theorem t145130_ok : checkTreeNode 11 72 11 [2,0,6,1,0,10,4,9,5,3] [] [] t145130 = true := by
  decide +kernel
def t145129 : CertTree := (.conflictDup 2 5 7 10)
theorem t145129_ok : checkTreeNode 11 72 11 [2,0,6,1,10,0,4,9,5,3] [] [] t145129 = true := by
  decide +kernel
def t145128 : CertTree := (.conflictDup 1 4 7 10)
theorem t145128_ok : checkTreeNode 11 72 11 [2,10,6,1,0,0,4,9,5,3] [] [] t145128 = true := by
  decide +kernel
def t145127 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t145127_ok : checkTreeNode 11 72 11 [2,0,6,1,0,0,4,9,5,3] [10] [] t145127 = true := by
  decide +kernel
def t145126 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t145126_ok : checkTreeNode 11 72 11 [2,0,6,1,0,9,4,10,5,3] [] [] t145126 = true := by
  decide +kernel
def t145125 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145125_ok : checkTreeNode 11 72 11 [2,0,6,1,10,9,4,0,5,3] [] [] t145125 = true := by
  decide +kernel
def t145124 : CertTree := (.branch false t178956 [(4,t178957),(7,t178958)])
theorem t145124_ok : checkTreeNode 11 72 11 [2,10,6,1,0,9,4,0,5,3] [] [] t145124 = true := by
  dsimp only [t145124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178956_ok,t178957_ok,t178958_ok]
  decide +kernel
def t145123 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145123_ok : checkTreeNode 11 72 11 [2,0,6,1,0,9,4,0,5,3] [10] [] t145123 = true := by
  decide +kernel
def t145122 : CertTree := (.branch false t178952 [(1,t178953),(5,t178954),(7,t178955)])
theorem t145122_ok : checkTreeNode 11 72 11 [2,0,6,1,9,0,4,0,5,3] [] [] t145122 = true := by
  dsimp only [t145122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178952_ok,t178953_ok,t178954_ok,t178955_ok]
  decide +kernel
def t145121 : CertTree := (.conflictDup 0 4 7 10)
theorem t145121_ok : checkTreeNode 11 72 11 [2,9,6,1,0,0,4,10,5,3] [] [] t145121 = true := by
  decide +kernel
def t145120 : CertTree := (.advance 0 2 t178951)
theorem t145120_ok : checkTreeNode 11 72 11 [2,9,6,1,0,10,4,0,5,3] [] [] t145120 = true := by
  dsimp only [t145120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178951_ok]
  decide +kernel
def t145119 : CertTree := (.conflictDup 0 2 3 5)
theorem t145119_ok : checkTreeNode 11 72 11 [2,9,6,1,10,0,4,0,5,3] [] [] t145119 = true := by
  decide +kernel
def t145118 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t145118_ok : checkTreeNode 11 72 11 [2,9,6,1,0,0,4,0,5,3] [10] [] t145118 = true := by
  decide +kernel
def t105941 : CertTree := (.branch false t145197 [(1,t145198),(4,t145199),(5,t145200)])
theorem t105941_ok : checkTreeNode 11 72 10 [2,0,5,1,0,0,9,8,4,3] [] [] t105941 = true := by
  dsimp only [t105941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145197_ok,t145198_ok,t145199_ok,t145200_ok]
  decide +kernel
def t105940 : CertTree := (.branch false t145193 [(1,t145194),(4,t145195),(6,t145196)])
theorem t105940_ok : checkTreeNode 11 72 10 [2,0,5,1,0,9,0,8,4,3] [] [] t105940 = true := by
  dsimp only [t105940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145193_ok,t145194_ok,t145195_ok,t145196_ok]
  decide +kernel
def t105939 : CertTree := (.conflictDup 2 5 7 10)
theorem t105939_ok : checkTreeNode 11 72 10 [2,0,5,1,9,0,0,8,4,3] [] [] t105939 = true := by
  decide +kernel
def t105938 : CertTree := (.conflictDup 1 4 7 10)
theorem t105938_ok : checkTreeNode 11 72 10 [2,9,5,1,0,0,0,8,4,3] [] [] t105938 = true := by
  decide +kernel
def t105937 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t105937_ok : checkTreeNode 11 72 10 [2,0,5,1,0,0,0,8,4,3] [9] [] t105937 = true := by
  decide +kernel
def t105936 : CertTree := (.branch false t145189 [(1,t145190),(4,t145191),(5,t145192)])
theorem t105936_ok : checkTreeNode 11 72 10 [2,0,5,1,0,0,8,9,4,3] [] [] t105936 = true := by
  dsimp only [t105936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145189_ok,t145190_ok,t145191_ok,t145192_ok]
  decide +kernel
def t105935 : CertTree := (.branch false t145185 [(1,t145186),(4,t145187),(7,t145188)])
theorem t105935_ok : checkTreeNode 11 72 10 [2,0,5,1,0,9,8,0,4,3] [] [] t105935 = true := by
  dsimp only [t105935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145185_ok,t145186_ok,t145187_ok,t145188_ok]
  decide +kernel
def t105934 : CertTree := (.advance 3 5 t145184)
theorem t105934_ok : checkTreeNode 11 72 10 [2,0,5,1,9,0,8,0,4,3] [] [] t105934 = true := by
  dsimp only [t105934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145184_ok]
  decide +kernel
def t105933 : CertTree := (.dual 10000 [(3333,p 0x14840f2c52902946),(3334,p 0x318c)] [])
theorem t105933_ok : checkTreeNode 11 72 10 [2,9,5,1,0,0,8,0,4,3] [] [] t105933 = true := by
  decide +kernel
def t105932 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t105932_ok : checkTreeNode 11 72 10 [2,0,5,1,0,0,8,0,4,3] [9] [] t105932 = true := by
  decide +kernel
def t105931 : CertTree := (.branch false t145180 [(1,t145181),(4,t145182),(6,t145183)])
theorem t105931_ok : checkTreeNode 11 72 10 [2,0,5,1,0,8,0,9,4,3] [] [] t105931 = true := by
  dsimp only [t105931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145180_ok,t145181_ok,t145182_ok,t145183_ok]
  decide +kernel
def t105930 : CertTree := (.branch false t145176 [(1,t145177),(4,t145178),(7,t145179)])
theorem t105930_ok : checkTreeNode 11 72 10 [2,0,5,1,0,8,9,0,4,3] [] [] t105930 = true := by
  dsimp only [t105930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145176_ok,t145177_ok,t145178_ok,t145179_ok]
  decide +kernel
def t105929 : CertTree := (.advance 3 5 t145175)
theorem t105929_ok : checkTreeNode 11 72 10 [2,0,5,1,9,8,0,0,4,3] [] [] t105929 = true := by
  dsimp only [t105929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145175_ok]
  decide +kernel
def t105928 : CertTree := (.dual 3 [(1,p 0xa9e39cc2c52902946)] [])
theorem t105928_ok : checkTreeNode 11 72 10 [2,9,5,1,0,8,0,0,4,3] [] [] t105928 = true := by
  decide +kernel
def t105927 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105927_ok : checkTreeNode 11 72 10 [2,0,5,1,0,8,0,0,4,3] [9] [] t105927 = true := by
  decide +kernel
def t105876 : CertTree := (.advance 5 7 t145144)
theorem t105876_ok : checkTreeNode 11 72 10 [2,7,0,1,0,6,4,0,5,3] [] [] t105876 = true := by
  dsimp only [t105876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145144_ok]
  decide +kernel
def t105875 : CertTree := (.branch false t145140 [(1,t145141),(2,t145142),(5,t145143)])
theorem t105875_ok : checkTreeNode 11 72 10 [2,0,0,1,6,0,4,9,5,3] [] [] t105875 = true := by
  dsimp only [t105875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145140_ok,t145141_ok,t145142_ok,t145143_ok]
  decide +kernel
def t105874 : CertTree := (.branch false t145136 [(1,t145137),(2,t145138),(7,t145139)])
theorem t105874_ok : checkTreeNode 11 72 10 [2,0,0,1,6,9,4,0,5,3] [] [] t105874 = true := by
  dsimp only [t105874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145136_ok,t145137_ok,t145138_ok,t145139_ok]
  decide +kernel
def t105873 : CertTree := (.advance 2 4 t145135)
theorem t105873_ok : checkTreeNode 11 72 10 [2,0,9,1,6,0,4,0,5,3] [] [] t105873 = true := by
  dsimp only [t105873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145135_ok]
  decide +kernel
def t105872 : CertTree := (.branch false t145131 [(2,t145132),(5,t145133),(7,t145134)])
theorem t105872_ok : checkTreeNode 11 72 10 [2,9,0,1,6,0,4,0,5,3] [] [] t105872 = true := by
  dsimp only [t105872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145131_ok,t145132_ok,t145133_ok,t145134_ok]
  decide +kernel
def t105871 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t105871_ok : checkTreeNode 11 72 10 [2,0,0,1,6,0,4,0,5,3] [9] [] t105871 = true := by
  decide +kernel
def t105870 : CertTree := (.branch false t145127 [(1,t145128),(4,t145129),(5,t145130)])
theorem t105870_ok : checkTreeNode 11 72 10 [2,0,6,1,0,0,4,9,5,3] [] [] t105870 = true := by
  dsimp only [t105870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145127_ok,t145128_ok,t145129_ok,t145130_ok]
  decide +kernel
def t105869 : CertTree := (.branch false t145123 [(1,t145124),(4,t145125),(7,t145126)])
theorem t105869_ok : checkTreeNode 11 72 10 [2,0,6,1,0,9,4,0,5,3] [] [] t105869 = true := by
  dsimp only [t105869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145123_ok,t145124_ok,t145125_ok,t145126_ok]
  decide +kernel
def t105868 : CertTree := (.advance 3 5 t145122)
theorem t105868_ok : checkTreeNode 11 72 10 [2,0,6,1,9,0,4,0,5,3] [] [] t105868 = true := by
  dsimp only [t105868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145122_ok]
  decide +kernel
def t105867 : CertTree := (.branch false t145118 [(4,t145119),(5,t145120),(7,t145121)])
theorem t105867_ok : checkTreeNode 11 72 10 [2,9,6,1,0,0,4,0,5,3] [] [] t105867 = true := by
  dsimp only [t105867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145118_ok,t145119_ok,t145120_ok,t145121_ok]
  decide +kernel
def t105866 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t105866_ok : checkTreeNode 11 72 10 [2,0,6,1,0,0,4,0,5,3] [9] [] t105866 = true := by
  decide +kernel
def t66804 : CertTree := (.branch false t105937 [(1,t105938),(4,t105939),(5,t105940),(6,t105941)])
theorem t66804_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,0,8,4,3] [] [] t66804 = true := by
  dsimp only [t66804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105937_ok,t105938_ok,t105939_ok,t105940_ok,t105941_ok]
  decide +kernel
def t66803 : CertTree := (.branch false t105932 [(1,t105933),(4,t105934),(5,t105935),(7,t105936)])
theorem t66803_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,8,0,4,3] [] [] t66803 = true := by
  dsimp only [t66803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105932_ok,t105933_ok,t105934_ok,t105935_ok,t105936_ok]
  decide +kernel
def t66802 : CertTree := (.branch false t105927 [(1,t105928),(4,t105929),(6,t105930),(7,t105931)])
theorem t66802_ok : checkTreeNode 11 72 9 [2,0,5,1,0,8,0,0,4,3] [] [] t66802 = true := by
  dsimp only [t66802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105927_ok,t105928_ok,t105929_ok,t105930_ok,t105931_ok]
  decide +kernel
def t66801 : CertTree := (.dual 9999 [(667,p 0x5553c7314398818c3162882),(666,p 0x5553c6314318818c3162082),(2000,p 0x89e318c)] [])
theorem t66801_ok : checkTreeNode 11 72 9 [2,0,5,1,8,0,0,0,4,3] [] [] t66801 = true := by
  decide +kernel
def t66800 : CertTree := (.dual 5 [(1,p 0xaa279a2948),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t66800_ok : checkTreeNode 11 72 9 [2,8,5,1,0,0,0,0,4,3] [] [] t66800 = true := by
  decide +kernel
def t66799 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t66799_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,0,0,4,3] [8] [] t66799 = true := by
  decide +kernel
def t66745 : CertTree := (.advance 0 2 t105876)
theorem t66745_ok : checkTreeNode 11 72 9 [2,7,0,1,0,6,4,0,5,3] [] [] t66745 = true := by
  dsimp only [t66745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105876_ok]
  decide +kernel
def t66744 : CertTree := (.branch false t105871 [(1,t105872),(2,t105873),(5,t105874),(7,t105875)])
theorem t66744_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,4,0,5,3] [] [] t66744 = true := by
  dsimp only [t66744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105871_ok,t105872_ok,t105873_ok,t105874_ok,t105875_ok]
  decide +kernel
def t66743 : CertTree := (.branch false t105866 [(1,t105867),(4,t105868),(5,t105869),(7,t105870)])
theorem t66743_ok : checkTreeNode 11 72 9 [2,0,6,1,0,0,4,0,5,3] [] [] t66743 = true := by
  dsimp only [t66743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105866_ok,t105867_ok,t105868_ok,t105869_ok,t105870_ok]
  decide +kernel
def t35431 : CertTree := (.branch false t66799 [(1,t66800),(4,t66801),(5,t66802),(6,t66803),(7,t66804)])
theorem t35431_ok : checkTreeNode 11 72 8 [2,0,5,1,0,0,0,0,4,3] [] [] t35431 = true := by
  dsimp only [t35431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66799_ok,t66800_ok,t66801_ok,t66802_ok,t66803_ok,t66804_ok]
  decide +kernel
def t35389 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t35389_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,4,7,5,3] [] [] t35389 = true := by
  decide +kernel
def t35388 : CertTree := (.conflictDup 3 5 8 10)
theorem t35388_ok : checkTreeNode 11 72 8 [2,0,0,1,7,6,4,0,5,3] [] [] t35388 = true := by
  decide +kernel
def t35387 : CertTree := (.conflictDup 2 4 8 10)
theorem t35387_ok : checkTreeNode 11 72 8 [2,0,7,1,0,6,4,0,5,3] [] [] t35387 = true := by
  decide +kernel
def t35386 : CertTree := (.advance 8 10 t66745)
theorem t35386_ok : checkTreeNode 11 72 8 [2,7,0,1,0,6,4,0,5,3] [] [] t35386 = true := by
  dsimp only [t35386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66745_ok]
  decide +kernel
def t35385 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t35385_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,4,0,5,3] [7] [] t35385 = true := by
  decide +kernel
def t35384 : CertTree := (.advance 8 10 t66744)
theorem t35384_ok : checkTreeNode 11 72 8 [2,0,0,1,6,0,4,0,5,3] [] [] t35384 = true := by
  dsimp only [t35384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66744_ok]
  decide +kernel
def t35383 : CertTree := (.advance 8 10 t66743)
theorem t35383_ok : checkTreeNode 11 72 8 [2,0,6,1,0,0,4,0,5,3] [] [] t35383 = true := by
  dsimp only [t35383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66743_ok]
  decide +kernel
def t15928 : CertTree := (.advance 8 10 t35431)
theorem t15928_ok : checkTreeNode 11 72 7 [2,0,5,1,0,0,0,0,4,3] [] [] t15928 = true := by
  dsimp only [t15928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35431_ok]
  decide +kernel
def t15902 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t15902_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,4,6,5,3] [] [] t15902 = true := by
  decide +kernel
def t15901 : CertTree := (.branch false t35385 [(1,t35386),(2,t35387),(4,t35388),(7,t35389)])
theorem t15901_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,4,0,5,3] [] [] t15901 = true := by
  dsimp only [t15901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35385_ok,t35386_ok,t35387_ok,t35388_ok,t35389_ok]
  decide +kernel
def t15900 : CertTree := (.advance 3 5 t35384)
theorem t15900_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,4,0,5,3] [] [] t15900 = true := by
  dsimp only [t15900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35384_ok]
  decide +kernel
def t15899 : CertTree := (.advance 2 4 t35383)
theorem t15899_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,4,0,5,3] [] [] t15899 = true := by
  dsimp only [t15899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35383_ok]
  decide +kernel
def t15898 : CertTree := (.conflictDup 0 2 8 10)
theorem t15898_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,4,0,5,3] [] [] t15898 = true := by
  decide +kernel
def t15897 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t15897_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,4,0,5,3] [6] [] t15897 = true := by
  decide +kernel
def t5479 : CertTree := (.advance 2 4 t15928)
theorem t5479_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,0,0,4,3] [] [] t5479 = true := by
  dsimp only [t5479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15928_ok]
  decide +kernel
def t5478 : CertTree := (.conflictDup 0 2 8 10)
theorem t5478_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,0,0,4,3] [] [] t5478 = true := by
  decide +kernel
def t5477 : CertTree := (.dual 30 [(1,p 0x155554472906962882),(2,p 0x155513c62905922082),(2,p 0x153cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t5477_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,0,4,3] [5] [] t5477 = true := by
  decide +kernel
def t5469 : CertTree := (.branch false t15897 [(1,t15898),(2,t15899),(4,t15900),(5,t15901),(7,t15902)])
theorem t5469_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,0,5,3] [] [] t5469 = true := by
  dsimp only [t5469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15897_ok,t15898_ok,t15899_ok,t15900_ok,t15901_ok,t15902_ok]
  decide +kernel
end Pure11L72
