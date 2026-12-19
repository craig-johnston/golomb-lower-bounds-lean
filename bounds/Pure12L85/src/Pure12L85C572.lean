import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209020 : CertTree := (.conflictDup 0 5 7 11)
theorem t209020_ok : checkTreeNode 12 85 16 [1,3,9,11,7,0,5,15,6,8,2] [] [] t209020 = true := by
  decide +kernel
def t209019 : CertTree := (.conflictDup 2 4 5 7)
theorem t209019_ok : checkTreeNode 12 85 16 [1,3,9,11,7,15,5,0,6,8,2] [] [] t209019 = true := by
  decide +kernel
def t209018 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209018_ok : checkTreeNode 12 85 16 [1,3,9,11,7,0,5,0,6,8,2] [15] [] t209018 = true := by
  decide +kernel
def t209017 : CertTree := (.conflictDup 6 8 8 11)
theorem t209017_ok : checkTreeNode 12 85 16 [1,3,7,0,9,8,5,15,6,12,2] [] [] t209017 = true := by
  decide +kernel
def t209016 : CertTree := (.conflictDup 2 4 4 7)
theorem t209016_ok : checkTreeNode 12 85 16 [1,3,7,15,9,8,5,0,6,12,2] [] [] t209016 = true := by
  decide +kernel
def t209015 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t209015_ok : checkTreeNode 12 85 16 [1,3,7,0,9,8,5,0,6,12,2] [15] [] t209015 = true := by
  decide +kernel
def t204390 : CertTree := (.branch false t209018 [(5,t209019),(7,t209020)])
theorem t204390_ok : checkTreeNode 12 85 15 [1,3,9,11,7,0,5,0,6,8,2] [] [] t204390 = true := by
  dsimp only [t204390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209018_ok,t209019_ok,t209020_ok]
  decide +kernel
def t204389 : CertTree := (.branch false t209015 [(3,t209016),(7,t209017)])
theorem t204389_ok : checkTreeNode 12 85 15 [1,3,7,0,9,8,5,0,6,12,2] [] [] t204389 = true := by
  dsimp only [t204389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209015_ok,t209016_ok,t209017_ok]
  decide +kernel
def t193148 : CertTree := (.conflictDup 3 6 7 10)
theorem t193148_ok : checkTreeNode 12 85 14 [1,3,0,9,11,7,5,13,6,8,2] [] [] t193148 = true := by
  decide +kernel
def t193147 : CertTree := (.conflictDup 1 3 8 11)
theorem t193147_ok : checkTreeNode 12 85 14 [1,3,13,9,11,7,5,0,6,8,2] [] [] t193147 = true := by
  decide +kernel
def t193146 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193146_ok : checkTreeNode 12 85 14 [1,3,0,9,11,7,5,0,6,8,2] [13] [] t193146 = true := by
  decide +kernel
def t193145 : CertTree := (.advance 8 10 t204390)
theorem t193145_ok : checkTreeNode 12 85 14 [1,3,9,11,7,0,5,0,6,8,2] [] [] t193145 = true := by
  dsimp only [t193145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204390_ok]
  decide +kernel
def t193144 : CertTree := (.advance 9 11 t204389)
theorem t193144_ok : checkTreeNode 12 85 14 [1,3,7,0,9,8,5,0,6,12,2] [] [] t193144 = true := by
  dsimp only [t193144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204389_ok]
  decide +kernel
def t169978 : CertTree := (.conflictDup 5 7 7 9)
theorem t169978_ok : checkTreeNode 12 85 13 [1,3,0,10,8,12,5,11,6,7,2] [] [] t169978 = true := by
  decide +kernel
def t169977 : CertTree := (.conflictDup 1 3 8 11)
theorem t169977_ok : checkTreeNode 12 85 13 [1,3,12,10,8,0,5,11,6,7,2] [] [] t169977 = true := by
  decide +kernel
def t169976 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169976_ok : checkTreeNode 12 85 13 [1,3,0,10,8,0,5,11,6,7,2] [12] [] t169976 = true := by
  decide +kernel
def t169975 : CertTree := (.conflictDup 3 5 7 9)
theorem t169975_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,5,12,6,7,2] [] [] t169975 = true := by
  decide +kernel
def t169974 : CertTree := (.conflictDup 1 3 8 11)
theorem t169974_ok : checkTreeNode 12 85 13 [1,3,12,10,8,11,5,0,6,7,2] [] [] t169974 = true := by
  decide +kernel
def t169973 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169973_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,5,0,6,7,2] [12] [] t169973 = true := by
  decide +kernel
def t169972 : CertTree := (.conflictDup 5 7 7 9)
theorem t169972_ok : checkTreeNode 12 85 13 [1,3,0,8,10,12,5,11,6,7,2] [] [] t169972 = true := by
  decide +kernel
def t169971 : CertTree := (.conflictDup 1 3 8 11)
theorem t169971_ok : checkTreeNode 12 85 13 [1,3,12,8,10,0,5,11,6,7,2] [] [] t169971 = true := by
  decide +kernel
def t169970 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169970_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,5,11,6,7,2] [12] [] t169970 = true := by
  decide +kernel
def t169969 : CertTree := (.conflictDup 3 5 7 9)
theorem t169969_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,5,12,6,7,2] [] [] t169969 = true := by
  decide +kernel
def t169968 : CertTree := (.conflictDup 1 3 8 11)
theorem t169968_ok : checkTreeNode 12 85 13 [1,3,12,8,10,11,5,0,6,7,2] [] [] t169968 = true := by
  decide +kernel
def t169967 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169967_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,5,0,6,7,2] [12] [] t169967 = true := by
  decide +kernel
def t169966 : CertTree := (.branch false t193146 [(2,t193147),(7,t193148)])
theorem t169966_ok : checkTreeNode 12 85 13 [1,3,0,9,11,7,5,0,6,8,2] [] [] t169966 = true := by
  dsimp only [t169966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193146_ok,t193147_ok,t193148_ok]
  decide +kernel
def t169965 : CertTree := (.advance 0 3 t193145)
theorem t169965_ok : checkTreeNode 12 85 13 [1,3,9,11,7,0,5,0,6,8,2] [] [] t169965 = true := by
  dsimp only [t169965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193145_ok]
  decide +kernel
def t169964 : CertTree := (.advance 5 7 t193144)
theorem t169964_ok : checkTreeNode 12 85 13 [1,3,7,0,9,8,5,0,6,12,2] [] [] t169964 = true := by
  dsimp only [t169964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193144_ok]
  decide +kernel
def t169963 : CertTree := (.conflictDup 4 6 6 8)
theorem t169963_ok : checkTreeNode 12 85 13 [1,3,7,0,9,8,5,12,6,0,2] [] [] t169963 = true := by
  decide +kernel
def t169962 : CertTree := (.conflictDup 1 4 4 7)
theorem t169962_ok : checkTreeNode 12 85 13 [1,3,7,12,9,8,5,0,6,0,2] [] [] t169962 = true := by
  decide +kernel
def t169961 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169961_ok : checkTreeNode 12 85 13 [1,3,7,0,9,8,5,0,6,0,2] [12] [] t169961 = true := by
  decide +kernel
def t169960 : CertTree := (.conflictDup 6 8 9 11)
theorem t169960_ok : checkTreeNode 12 85 13 [1,3,7,0,8,0,5,9,6,12,2] [] [] t169960 = true := by
  decide +kernel
def t169959 : CertTree := (.conflictDup 4 6 6 9)
theorem t169959_ok : checkTreeNode 12 85 13 [1,3,7,0,8,12,5,9,6,0,2] [] [] t169959 = true := by
  decide +kernel
def t169958 : CertTree := (.conflictDup 3 5 6 9)
theorem t169958_ok : checkTreeNode 12 85 13 [1,3,7,12,8,0,5,9,6,0,2] [] [] t169958 = true := by
  decide +kernel
def t169957 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169957_ok : checkTreeNode 12 85 13 [1,3,7,0,8,0,5,9,6,0,2] [12] [] t169957 = true := by
  decide +kernel
def t169956 : CertTree := (.conflictDup 5 7 9 11)
theorem t169956_ok : checkTreeNode 12 85 13 [1,3,7,0,8,9,5,0,6,12,2] [] [] t169956 = true := by
  decide +kernel
def t169955 : CertTree := (.conflictDup 4 6 6 8)
theorem t169955_ok : checkTreeNode 12 85 13 [1,3,7,0,8,9,5,12,6,0,2] [] [] t169955 = true := by
  decide +kernel
def t169954 : CertTree := (.conflictDup 1 4 4 7)
theorem t169954_ok : checkTreeNode 12 85 13 [1,3,7,12,8,9,5,0,6,0,2] [] [] t169954 = true := by
  decide +kernel
def t169953 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169953_ok : checkTreeNode 12 85 13 [1,3,7,0,8,9,5,0,6,0,2] [12] [] t169953 = true := by
  decide +kernel
def t134710 : CertTree := (.branch false t169976 [(2,t169977),(5,t169978)])
theorem t134710_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,5,11,6,7,2] [] [] t134710 = true := by
  dsimp only [t134710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169976_ok,t169977_ok,t169978_ok]
  decide +kernel
def t134709 : CertTree := (.branch false t169973 [(2,t169974),(7,t169975)])
theorem t134709_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,5,0,6,7,2] [] [] t134709 = true := by
  dsimp only [t134709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169973_ok,t169974_ok,t169975_ok]
  decide +kernel
def t134708 : CertTree := (.conflictDup 0 3 8 11)
theorem t134708_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,5,0,6,7,2] [] [] t134708 = true := by
  decide +kernel
def t134707 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134707_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,5,0,6,7,2] [11] [] t134707 = true := by
  decide +kernel
def t134706 : CertTree := (.branch false t169970 [(2,t169971),(5,t169972)])
theorem t134706_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,5,11,6,7,2] [] [] t134706 = true := by
  dsimp only [t134706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169970_ok,t169971_ok,t169972_ok]
  decide +kernel
def t134705 : CertTree := (.branch false t169967 [(2,t169968),(7,t169969)])
theorem t134705_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,5,0,6,7,2] [] [] t134705 = true := by
  dsimp only [t134705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169967_ok,t169968_ok,t169969_ok]
  decide +kernel
def t134704 : CertTree := (.conflictDup 0 3 8 11)
theorem t134704_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,5,0,6,7,2] [] [] t134704 = true := by
  decide +kernel
def t134703 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134703_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,5,0,6,7,2] [11] [] t134703 = true := by
  decide +kernel
def t134702 : CertTree := (.conflictDup 6 8 8 11)
theorem t134702_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,11,6,8,2] [] [] t134702 = true := by
  decide +kernel
def t134701 : CertTree := (.advance 5 7 t169966)
theorem t134701_ok : checkTreeNode 12 85 12 [1,3,0,9,11,7,5,0,6,8,2] [] [] t134701 = true := by
  dsimp only [t134701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169966_ok]
  decide +kernel
def t134700 : CertTree := (.conflictDup 1 3 8 10)
theorem t134700_ok : checkTreeNode 12 85 12 [1,3,11,9,0,7,5,0,6,8,2] [] [] t134700 = true := by
  decide +kernel
def t134699 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134699_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,0,6,8,2] [11] [] t134699 = true := by
  decide +kernel
def t134698 : CertTree := (.conflictDup 6 8 8 11)
theorem t134698_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,5,11,6,8,2] [] [] t134698 = true := by
  decide +kernel
def t134697 : CertTree := (.conflictDup 5 7 8 11)
theorem t134697_ok : checkTreeNode 12 85 12 [1,3,9,0,7,11,5,0,6,8,2] [] [] t134697 = true := by
  decide +kernel
def t134696 : CertTree := (.advance 1 3 t169965)
theorem t134696_ok : checkTreeNode 12 85 12 [1,3,9,11,7,0,5,0,6,8,2] [] [] t134696 = true := by
  dsimp only [t134696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169965_ok]
  decide +kernel
def t134695 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t134695_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,5,0,6,8,2] [11] [] t134695 = true := by
  decide +kernel
def t134694 : CertTree := (.conflictDup 6 8 8 10)
theorem t134694_ok : checkTreeNode 12 85 12 [1,3,0,7,8,9,5,11,6,10,2] [] [] t134694 = true := by
  decide +kernel
def t134693 : CertTree := (.conflictDup 2 4 8 11)
theorem t134693_ok : checkTreeNode 12 85 12 [1,3,11,7,8,9,5,0,6,10,2] [] [] t134693 = true := by
  decide +kernel
def t134692 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t134692_ok : checkTreeNode 12 85 12 [1,3,0,7,8,9,5,0,6,10,2] [11] [] t134692 = true := by
  decide +kernel
def t134691 : CertTree := (.branch false t169961 [(3,t169962),(7,t169963),(9,t169964)])
theorem t134691_ok : checkTreeNode 12 85 12 [1,3,7,0,9,8,5,0,6,0,2] [] [] t134691 = true := by
  dsimp only [t134691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169961_ok,t169962_ok,t169963_ok,t169964_ok]
  decide +kernel
def t134690 : CertTree := (.branch false t169957 [(3,t169958),(5,t169959),(9,t169960)])
theorem t134690_ok : checkTreeNode 12 85 12 [1,3,7,0,8,0,5,9,6,0,2] [] [] t134690 = true := by
  dsimp only [t134690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169957_ok,t169958_ok,t169959_ok,t169960_ok]
  decide +kernel
def t134689 : CertTree := (.branch false t169953 [(3,t169954),(7,t169955),(9,t169956)])
theorem t134689_ok : checkTreeNode 12 85 12 [1,3,7,0,8,9,5,0,6,0,2] [] [] t134689 = true := by
  dsimp only [t134689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169953_ok,t169954_ok,t169955_ok,t169956_ok]
  decide +kernel
def t96551 : CertTree := (.conflictDup 6 8 8 11)
theorem t96551_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,5,10,6,7,2] [] [] t96551 = true := by
  decide +kernel
def t96550 : CertTree := (.conflictDup 5 7 8 11)
theorem t96550_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,5,0,6,7,2] [] [] t96550 = true := by
  decide +kernel
def t96549 : CertTree := (.branch false t134707 [(2,t134708),(5,t134709),(7,t134710)])
theorem t96549_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,5,0,6,7,2] [] [] t96549 = true := by
  dsimp only [t96549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134707_ok,t134708_ok,t134709_ok,t134710_ok]
  decide +kernel
def t96548 : CertTree := (.conflictDup 1 3 8 10)
theorem t96548_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,5,0,6,7,2] [] [] t96548 = true := by
  decide +kernel
def t96547 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t96547_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,5,0,6,7,2] [10] [] t96547 = true := by
  decide +kernel
def t96546 : CertTree := (.conflictDup 6 8 8 11)
theorem t96546_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,5,10,6,7,2] [] [] t96546 = true := by
  decide +kernel
def t96545 : CertTree := (.conflictDup 5 7 8 11)
theorem t96545_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,5,0,6,7,2] [] [] t96545 = true := by
  decide +kernel
def t96544 : CertTree := (.branch false t134703 [(2,t134704),(5,t134705),(7,t134706)])
theorem t96544_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,5,0,6,7,2] [] [] t96544 = true := by
  dsimp only [t96544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134703_ok,t134704_ok,t134705_ok,t134706_ok]
  decide +kernel
def t96543 : CertTree := (.conflictDup 1 3 8 10)
theorem t96543_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,5,0,6,7,2] [] [] t96543 = true := by
  decide +kernel
def t96542 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t96542_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,5,0,6,7,2] [10] [] t96542 = true := by
  decide +kernel
def t96541 : CertTree := (.branch false t134699 [(2,t134700),(4,t134701),(7,t134702)])
theorem t96541_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,0,6,8,2] [] [] t96541 = true := by
  dsimp only [t96541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134699_ok,t134700_ok,t134701_ok,t134702_ok]
  decide +kernel
def t96540 : CertTree := (.conflictDup 5 7 9 11)
theorem t96540_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,5,0,6,10,2] [] [] t96540 = true := by
  decide +kernel
def t96539 : CertTree := (.conflictDup 4 6 6 8)
theorem t96539_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,5,10,6,0,2] [] [] t96539 = true := by
  decide +kernel
def t96538 : CertTree := (.dual 10001 [(1429,p 0x2e5a924c941c420c),(714,p 0x172d49264a0e),(357,p 0x2e5a92)] [])
theorem t96538_ok : checkTreeNode 12 85 11 [1,3,10,9,8,7,5,0,6,0,2] [] [] t96538 = true := by
  decide +kernel
def t96537 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96537_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,5,0,6,0,2] [10] [] t96537 = true := by
  decide +kernel
def t96536 : CertTree := (.conflictDup 6 8 8 10)
theorem t96536_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,5,10,6,9,2] [] [] t96536 = true := by
  decide +kernel
def t96535 : CertTree := (.conflictDup 4 6 8 11)
theorem t96535_ok : checkTreeNode 12 85 11 [1,3,0,8,10,7,5,0,6,9,2] [] [] t96535 = true := by
  decide +kernel
def t96534 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t96534_ok : checkTreeNode 12 85 11 [1,3,10,8,0,7,5,0,6,9,2] [] [] t96534 = true := by
  decide +kernel
def t96533 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96533_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,5,0,6,9,2] [10] [] t96533 = true := by
  decide +kernel
def t96532 : CertTree := (.conflictDup 5 7 9 11)
theorem t96532_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,5,0,6,10,2] [] [] t96532 = true := by
  decide +kernel
def t96531 : CertTree := (.conflictDup 4 6 7 9)
theorem t96531_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,5,10,6,0,2] [] [] t96531 = true := by
  decide +kernel
def t96530 : CertTree := (.conflictDup 1 4 4 7)
theorem t96530_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,5,0,6,0,2] [] [] t96530 = true := by
  decide +kernel
def t96529 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96529_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,5,0,6,0,2] [10] [] t96529 = true := by
  decide +kernel
def t96528 : CertTree := (.branch false t134695 [(3,t134696),(5,t134697),(7,t134698)])
theorem t96528_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,5,0,6,8,2] [] [] t96528 = true := by
  dsimp only [t96528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134695_ok,t134696_ok,t134697_ok,t134698_ok]
  decide +kernel
def t96527 : CertTree := (.conflictDup 4 6 8 11)
theorem t96527_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,5,8,6,9,2] [] [] t96527 = true := by
  decide +kernel
def t96526 : CertTree := (.conflictDup 3 5 8 11)
theorem t96526_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,5,8,6,9,2] [] [] t96526 = true := by
  decide +kernel
def t96525 : CertTree := (.conflictDup 0 3 7 9)
theorem t96525_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,5,8,6,9,2] [] [] t96525 = true := by
  decide +kernel
def t96524 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96524_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,8,6,9,2] [10] [] t96524 = true := by
  decide +kernel
def t96523 : CertTree := (.conflictDup 3 5 8 10)
theorem t96523_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,5,0,6,10,2] [] [] t96523 = true := by
  decide +kernel
def t96522 : CertTree := (.conflictDup 3 5 7 9)
theorem t96522_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,5,10,6,0,2] [] [] t96522 = true := by
  decide +kernel
def t96521 : CertTree := (.conflictDup 1 3 5 7)
theorem t96521_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,5,0,6,0,2] [] [] t96521 = true := by
  decide +kernel
def t96520 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96520_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,5,0,6,0,2] [10] [] t96520 = true := by
  decide +kernel
def t96519 : CertTree := (.conflictDup 4 6 8 10)
theorem t96519_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,5,0,6,10,2] [] [] t96519 = true := by
  decide +kernel
def t96518 : CertTree := (.conflictDup 4 6 7 9)
theorem t96518_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,5,10,6,0,2] [] [] t96518 = true := by
  decide +kernel
def t96517 : CertTree := (.conflictDup 0 3 5 7)
theorem t96517_ok : checkTreeNode 12 85 11 [1,3,10,8,7,9,5,0,6,0,2] [] [] t96517 = true := by
  decide +kernel
def t96516 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96516_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,5,0,6,0,2] [10] [] t96516 = true := by
  decide +kernel
def t96515 : CertTree := (.conflictDup 0 3 9 11)
theorem t96515_ok : checkTreeNode 12 85 11 [1,3,8,0,7,0,5,9,6,10,2] [] [] t96515 = true := by
  decide +kernel
def t96514 : CertTree := (.conflictDup 5 7 7 9)
theorem t96514_ok : checkTreeNode 12 85 11 [1,3,8,0,7,10,5,9,6,0,2] [] [] t96514 = true := by
  decide +kernel
def t96513 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c99062873103186),(3,p 0x5cb5245a904473143188),(3,p 0x172d491e318a),(1,p 0xb528318c)] [])
theorem t96513_ok : checkTreeNode 12 85 11 [1,3,8,10,7,0,5,9,6,0,2] [] [] t96513 = true := by
  decide +kernel
def t96512 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t96512_ok : checkTreeNode 12 85 11 [1,3,8,0,7,0,5,9,6,0,2] [10] [] t96512 = true := by
  decide +kernel
def t96511 : CertTree := (.conflictDup 0 3 9 11)
theorem t96511_ok : checkTreeNode 12 85 11 [1,3,8,0,7,9,5,0,6,10,2] [] [] t96511 = true := by
  decide +kernel
def t96510 : CertTree := (.conflictDup 4 6 7 9)
theorem t96510_ok : checkTreeNode 12 85 11 [1,3,8,0,7,9,5,10,6,0,2] [] [] t96510 = true := by
  decide +kernel
def t96509 : CertTree := (.conflictDup 1 4 4 7)
theorem t96509_ok : checkTreeNode 12 85 11 [1,3,8,10,7,9,5,0,6,0,2] [] [] t96509 = true := by
  decide +kernel
def t96508 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t96508_ok : checkTreeNode 12 85 11 [1,3,8,0,7,9,5,0,6,0,2] [10] [] t96508 = true := by
  decide +kernel
def t96507 : CertTree := (.conflictDup 6 8 8 10)
theorem t96507_ok : checkTreeNode 12 85 11 [1,3,0,7,0,8,5,10,6,9,2] [] [] t96507 = true := by
  decide +kernel
def t96506 : CertTree := (.conflictDup 3 5 8 11)
theorem t96506_ok : checkTreeNode 12 85 11 [1,3,0,7,10,8,5,0,6,9,2] [] [] t96506 = true := by
  decide +kernel
def t96505 : CertTree := (.conflictDup 2 4 8 11)
theorem t96505_ok : checkTreeNode 12 85 11 [1,3,10,7,0,8,5,0,6,9,2] [] [] t96505 = true := by
  decide +kernel
def t96504 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96504_ok : checkTreeNode 12 85 11 [1,3,0,7,0,8,5,0,6,9,2] [10] [] t96504 = true := by
  decide +kernel
def t96503 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96503_ok : checkTreeNode 12 85 11 [1,3,0,7,0,8,5,9,6,10,2] [] [] t96503 = true := by
  decide +kernel
def t96502 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t96502_ok : checkTreeNode 12 85 11 [1,3,0,7,10,8,5,9,6,0,2] [] [] t96502 = true := by
  decide +kernel
def t96501 : CertTree := (.conflictDup 1 4 6 9)
theorem t96501_ok : checkTreeNode 12 85 11 [1,3,10,7,0,8,5,9,6,0,2] [] [] t96501 = true := by
  decide +kernel
def t96500 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96500_ok : checkTreeNode 12 85 11 [1,3,0,7,0,8,5,9,6,0,2] [10] [] t96500 = true := by
  decide +kernel
def t96499 : CertTree := (.conflictDup 3 5 8 10)
theorem t96499_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,5,0,6,10,2] [] [] t96499 = true := by
  decide +kernel
def t96498 : CertTree := (.conflictDup 3 5 7 9)
theorem t96498_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,5,10,6,0,2] [] [] t96498 = true := by
  decide +kernel
def t96497 : CertTree := (.conflictDup 1 3 5 7)
theorem t96497_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,5,0,6,0,2] [] [] t96497 = true := by
  decide +kernel
def t96496 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96496_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,5,0,6,0,2] [10] [] t96496 = true := by
  decide +kernel
def t96495 : CertTree := (.branch false t134692 [(2,t134693),(7,t134694)])
theorem t96495_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,5,0,6,10,2] [] [] t96495 = true := by
  dsimp only [t96495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134692_ok,t134693_ok,t134694_ok]
  decide +kernel
def t96494 : CertTree := (.conflictDup 3 5 6 8)
theorem t96494_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,5,10,6,0,2] [] [] t96494 = true := by
  decide +kernel
def t96493 : CertTree := (.conflictDup 0 3 5 7)
theorem t96493_ok : checkTreeNode 12 85 11 [1,3,10,7,8,9,5,0,6,0,2] [] [] t96493 = true := by
  decide +kernel
def t96492 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96492_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,5,0,6,0,2] [10] [] t96492 = true := by
  decide +kernel
def t96491 : CertTree := (.advance 0 3 t134691)
theorem t96491_ok : checkTreeNode 12 85 11 [1,3,7,0,9,8,5,0,6,0,2] [] [] t96491 = true := by
  dsimp only [t96491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134691_ok]
  decide +kernel
def t96490 : CertTree := (.advance 0 3 t134690)
theorem t96490_ok : checkTreeNode 12 85 11 [1,3,7,0,8,0,5,9,6,0,2] [] [] t96490 = true := by
  dsimp only [t96490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134690_ok]
  decide +kernel
def t96489 : CertTree := (.advance 0 3 t134689)
theorem t96489_ok : checkTreeNode 12 85 11 [1,3,7,0,8,9,5,0,6,0,2] [] [] t96489 = true := by
  dsimp only [t96489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134689_ok]
  decide +kernel
def t59123 : CertTree := (.branch false t96547 [(2,t96548),(3,t96549),(5,t96550),(7,t96551)])
theorem t59123_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,5,0,6,7,2] [] [] t59123 = true := by
  dsimp only [t59123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96547_ok,t96548_ok,t96549_ok,t96550_ok,t96551_ok]
  decide +kernel
def t59122 : CertTree := (.branch false t96542 [(2,t96543),(4,t96544),(5,t96545),(7,t96546)])
theorem t59122_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,5,0,6,7,2] [] [] t59122 = true := by
  dsimp only [t59122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96542_ok,t96543_ok,t96544_ok,t96545_ok,t96546_ok]
  decide +kernel
def t59121 : CertTree := (.conflictDup 6 8 8 10)
theorem t59121_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,9,6,8,2] [] [] t59121 = true := by
  decide +kernel
def t59120 : CertTree := (.conflictDup 4 6 8 11)
theorem t59120_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,5,0,6,8,2] [] [] t59120 = true := by
  decide +kernel
def t59119 : CertTree := (.advance 9 11 t96541)
theorem t59119_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,5,0,6,8,2] [] [] t59119 = true := by
  dsimp only [t59119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96541_ok]
  decide +kernel
def t59118 : CertTree := (.conflictDup 1 3 5 7)
theorem t59118_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,5,0,6,8,2] [] [] t59118 = true := by
  decide +kernel
def t59117 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t59117_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,0,6,8,2] [9] [] t59117 = true := by
  decide +kernel
def t59116 : CertTree := (.conflictDup 4 6 8 10)
theorem t59116_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,0,6,9,2] [] [] t59116 = true := by
  decide +kernel
def t59115 : CertTree := (.conflictDup 4 6 7 9)
theorem t59115_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,9,6,0,2] [] [] t59115 = true := by
  decide +kernel
def t59114 : CertTree := (.branch false t96537 [(2,t96538),(7,t96539),(9,t96540)])
theorem t59114_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,5,0,6,0,2] [] [] t59114 = true := by
  dsimp only [t59114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96537_ok,t96538_ok,t96539_ok,t96540_ok]
  decide +kernel
def t59113 : CertTree := (.conflictDup 1 3 5 7)
theorem t59113_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,5,0,6,0,2] [] [] t59113 = true := by
  decide +kernel
def t59112 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t59112_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,5,0,6,0,2] [9] [] t59112 = true := by
  decide +kernel
def t59111 : CertTree := (.branch false t96533 [(2,t96534),(4,t96535),(7,t96536)])
theorem t59111_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,5,0,6,9,2] [] [] t59111 = true := by
  dsimp only [t59111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96533_ok,t96534_ok,t96535_ok,t96536_ok]
  decide +kernel
def t59110 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59110_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,5,9,6,0,2] [] [] t59110 = true := by
  decide +kernel
def t59109 : CertTree := (.branch false t96529 [(2,t96530),(7,t96531),(9,t96532)])
theorem t59109_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,5,0,6,0,2] [] [] t59109 = true := by
  dsimp only [t59109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96529_ok,t96530_ok,t96531_ok,t96532_ok]
  decide +kernel
def t59108 : CertTree := (.conflictDup 1 3 5 7)
theorem t59108_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,5,0,6,0,2] [] [] t59108 = true := by
  decide +kernel
def t59107 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t59107_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,5,0,6,0,2] [9] [] t59107 = true := by
  decide +kernel
def t59106 : CertTree := (.conflictDup 6 8 8 10)
theorem t59106_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,9,6,8,2] [] [] t59106 = true := by
  decide +kernel
def t59105 : CertTree := (.conflictDup 4 6 8 11)
theorem t59105_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,5,0,6,8,2] [] [] t59105 = true := by
  decide +kernel
def t59104 : CertTree := (.conflictDup 3 5 8 11)
theorem t59104_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,5,0,6,8,2] [] [] t59104 = true := by
  decide +kernel
def t59103 : CertTree := (.advance 9 11 t96528)
theorem t59103_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,5,0,6,8,2] [] [] t59103 = true := by
  dsimp only [t59103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96528_ok]
  decide +kernel
def t59102 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t59102_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,0,6,8,2] [9] [] t59102 = true := by
  decide +kernel
def t59101 : CertTree := (.branch false t96524 [(2,t96525),(3,t96526),(5,t96527)])
theorem t59101_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,8,6,9,2] [] [] t59101 = true := by
  dsimp only [t59101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96524_ok,t96525_ok,t96526_ok,t96527_ok]
  decide +kernel
def t59100 : CertTree := (.conflictDup 5 7 7 9)
theorem t59100_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,5,8,6,0,2] [] [] t59100 = true := by
  decide +kernel
def t59099 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t59099_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,5,8,6,0,2] [] [] t59099 = true := by
  decide +kernel
def t59098 : CertTree := (.conflictDup 0 3 6 8)
theorem t59098_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,5,8,6,0,2] [] [] t59098 = true := by
  decide +kernel
def t59097 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t59097_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,8,6,0,2] [9] [] t59097 = true := by
  decide +kernel
def t59096 : CertTree := (.conflictDup 4 6 8 10)
theorem t59096_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,0,6,9,2] [] [] t59096 = true := by
  decide +kernel
def t59095 : CertTree := (.conflictDup 4 6 7 9)
theorem t59095_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,9,6,0,2] [] [] t59095 = true := by
  decide +kernel
def t59094 : CertTree := (.branch false t96520 [(2,t96521),(7,t96522),(9,t96523)])
theorem t59094_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,5,0,6,0,2] [] [] t59094 = true := by
  dsimp only [t59094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96520_ok,t96521_ok,t96522_ok,t96523_ok]
  decide +kernel
def t59093 : CertTree := (.conflictDup 0 3 5 7)
theorem t59093_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,5,0,6,0,2] [] [] t59093 = true := by
  decide +kernel
def t59092 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t59092_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,5,0,6,0,2] [9] [] t59092 = true := by
  decide +kernel
def t59091 : CertTree := (.conflictDup 3 5 8 10)
theorem t59091_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,5,0,6,9,2] [] [] t59091 = true := by
  decide +kernel
def t59090 : CertTree := (.conflictDup 3 5 7 9)
theorem t59090_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,5,9,6,0,2] [] [] t59090 = true := by
  decide +kernel
def t59089 : CertTree := (.branch false t96516 [(2,t96517),(7,t96518),(9,t96519)])
theorem t59089_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,5,0,6,0,2] [] [] t59089 = true := by
  dsimp only [t59089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96516_ok,t96517_ok,t96518_ok,t96519_ok]
  decide +kernel
def t59088 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59088_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,5,0,6,0,2] [] [] t59088 = true := by
  decide +kernel
def t59087 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t59087_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,5,0,6,0,2] [9] [] t59087 = true := by
  decide +kernel
def t59086 : CertTree := (.conflictDup 1 3 9 11)
theorem t59086_ok : checkTreeNode 12 85 10 [1,3,8,0,7,0,5,0,6,9,2] [] [] t59086 = true := by
  decide +kernel
def t59085 : CertTree := (.branch false t96512 [(3,t96513),(5,t96514),(9,t96515)])
theorem t59085_ok : checkTreeNode 12 85 10 [1,3,8,0,7,0,5,9,6,0,2] [] [] t59085 = true := by
  dsimp only [t59085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96512_ok,t96513_ok,t96514_ok,t96515_ok]
  decide +kernel
def t59084 : CertTree := (.branch false t96508 [(3,t96509),(7,t96510),(9,t96511)])
theorem t59084_ok : checkTreeNode 12 85 10 [1,3,8,0,7,9,5,0,6,0,2] [] [] t59084 = true := by
  dsimp only [t59084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96508_ok,t96509_ok,t96510_ok,t96511_ok]
  decide +kernel
def t59083 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59083_ok : checkTreeNode 12 85 10 [1,3,8,9,7,0,5,0,6,0,2] [] [] t59083 = true := by
  decide +kernel
def t59082 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t59082_ok : checkTreeNode 12 85 10 [1,3,8,0,7,0,5,0,6,0,2] [9] [] t59082 = true := by
  decide +kernel
def t59081 : CertTree := (.conflictDup 6 8 8 10)
theorem t59081_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,9,6,8,2] [] [] t59081 = true := by
  decide +kernel
def t59080 : CertTree := (.conflictDup 5 7 8 10)
theorem t59080_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,5,0,6,8,2] [] [] t59080 = true := by
  decide +kernel
def t59079 : CertTree := (.conflictDup 3 5 8 11)
theorem t59079_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,5,0,6,8,2] [] [] t59079 = true := by
  decide +kernel
def t59078 : CertTree := (.conflictDup 2 4 8 11)
theorem t59078_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,5,0,6,8,2] [] [] t59078 = true := by
  decide +kernel
def t59077 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t59077_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,0,6,8,2] [9] [] t59077 = true := by
  decide +kernel
def t59076 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t59076_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,8,6,9,2] [] [] t59076 = true := by
  decide +kernel
def t59075 : CertTree := (.conflictDup 5 7 7 9)
theorem t59075_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,5,8,6,0,2] [] [] t59075 = true := by
  decide +kernel
def t59074 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t59074_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,5,8,6,0,2] [] [] t59074 = true := by
  decide +kernel
def t59073 : CertTree := (.conflictDup 1 4 6 9)
theorem t59073_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,5,8,6,0,2] [] [] t59073 = true := by
  decide +kernel
def t59072 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t59072_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,8,6,0,2] [9] [] t59072 = true := by
  decide +kernel
def t59071 : CertTree := (.branch false t96504 [(2,t96505),(4,t96506),(7,t96507)])
theorem t59071_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,5,0,6,9,2] [] [] t59071 = true := by
  dsimp only [t59071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96504_ok,t96505_ok,t96506_ok,t96507_ok]
  decide +kernel
def t59070 : CertTree := (.branch false t96500 [(2,t96501),(4,t96502),(9,t96503)])
theorem t59070_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,5,9,6,0,2] [] [] t59070 = true := by
  dsimp only [t59070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96500_ok,t96501_ok,t96502_ok,t96503_ok]
  decide +kernel
def t59069 : CertTree := (.branch false t96496 [(2,t96497),(7,t96498),(9,t96499)])
theorem t59069_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,5,0,6,0,2] [] [] t59069 = true := by
  dsimp only [t59069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96496_ok,t96497_ok,t96498_ok,t96499_ok]
  decide +kernel
def t59068 : CertTree := (.conflictDup 0 3 5 7)
theorem t59068_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,5,0,6,0,2] [] [] t59068 = true := by
  decide +kernel
def t59067 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t59067_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,5,0,6,0,2] [9] [] t59067 = true := by
  decide +kernel
def t59066 : CertTree := (.conflictDup 3 5 8 10)
theorem t59066_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,5,0,6,9,2] [] [] t59066 = true := by
  decide +kernel
def t59065 : CertTree := (.conflictDup 3 5 7 9)
theorem t59065_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,5,9,6,0,2] [] [] t59065 = true := by
  decide +kernel
def t59064 : CertTree := (.branch false t96492 [(2,t96493),(7,t96494),(9,t96495)])
theorem t59064_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,5,0,6,0,2] [] [] t59064 = true := by
  dsimp only [t59064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96492_ok,t96493_ok,t96494_ok,t96495_ok]
  decide +kernel
def t59063 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t59063_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,5,0,6,0,2] [] [] t59063 = true := by
  decide +kernel
def t59062 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t59062_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,5,0,6,0,2] [9] [] t59062 = true := by
  decide +kernel
def t59061 : CertTree := (.conflictDup 0 3 9 11)
theorem t59061_ok : checkTreeNode 12 85 10 [1,3,7,0,0,8,5,0,6,9,2] [] [] t59061 = true := by
  decide +kernel
def t59060 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t59060_ok : checkTreeNode 12 85 10 [1,3,7,0,0,8,5,9,6,0,2] [] [] t59060 = true := by
  decide +kernel
def t59059 : CertTree := (.advance 1 3 t96491)
theorem t59059_ok : checkTreeNode 12 85 10 [1,3,7,0,9,8,5,0,6,0,2] [] [] t59059 = true := by
  dsimp only [t59059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96491_ok]
  decide +kernel
def t59058 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t59058_ok : checkTreeNode 12 85 10 [1,3,7,9,0,8,5,0,6,0,2] [] [] t59058 = true := by
  decide +kernel
def t59057 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t59057_ok : checkTreeNode 12 85 10 [1,3,7,0,0,8,5,0,6,0,2] [9] [] t59057 = true := by
  decide +kernel
def t59056 : CertTree := (.conflictDup 0 3 9 11)
theorem t59056_ok : checkTreeNode 12 85 10 [1,3,7,0,8,0,5,0,6,9,2] [] [] t59056 = true := by
  decide +kernel
def t59055 : CertTree := (.advance 1 3 t96490)
theorem t59055_ok : checkTreeNode 12 85 10 [1,3,7,0,8,0,5,9,6,0,2] [] [] t59055 = true := by
  dsimp only [t59055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96490_ok]
  decide +kernel
def t59054 : CertTree := (.advance 1 3 t96489)
theorem t59054_ok : checkTreeNode 12 85 10 [1,3,7,0,8,9,5,0,6,0,2] [] [] t59054 = true := by
  dsimp only [t59054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96489_ok]
  decide +kernel
def t59053 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t59053_ok : checkTreeNode 12 85 10 [1,3,7,9,8,0,5,0,6,0,2] [] [] t59053 = true := by
  decide +kernel
def t59052 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t59052_ok : checkTreeNode 12 85 10 [1,3,7,0,8,0,5,0,6,0,2] [9] [] t59052 = true := by
  decide +kernel
def t31333 : CertTree := (.conflictDup 6 8 8 10)
theorem t31333_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,8,6,7,2] [] [] t31333 = true := by
  decide +kernel
def t31332 : CertTree := (.conflictDup 5 7 8 10)
theorem t31332_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,5,0,6,7,2] [] [] t31332 = true := by
  decide +kernel
def t31331 : CertTree := (.advance 9 11 t59123)
theorem t31331_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,5,0,6,7,2] [] [] t31331 = true := by
  dsimp only [t31331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59123_ok]
  decide +kernel
def t31330 : CertTree := (.advance 9 11 t59122)
theorem t31330_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,5,0,6,7,2] [] [] t31330 = true := by
  dsimp only [t31330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59122_ok]
  decide +kernel
def t31329 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t31329_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,5,0,6,7,2] [] [] t31329 = true := by
  decide +kernel
def t31328 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t31328_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,0,6,7,2] [8] [] t31328 = true := by
  decide +kernel
def t31327 : CertTree := (.branch false t59117 [(2,t59118),(3,t59119),(4,t59120),(7,t59121)])
theorem t31327_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,0,6,8,2] [] [] t31327 = true := by
  dsimp only [t31327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59117_ok,t59118_ok,t59119_ok,t59120_ok,t59121_ok]
  decide +kernel
def t31326 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31326_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,8,6,0,2] [] [] t31326 = true := by
  decide +kernel
def t31325 : CertTree := (.branch false t59112 [(2,t59113),(3,t59114),(7,t59115),(9,t59116)])
theorem t31325_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,5,0,6,0,2] [] [] t31325 = true := by
  dsimp only [t31325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59112_ok,t59113_ok,t59114_ok,t59115_ok,t59116_ok]
  decide +kernel
def t31324 : CertTree := (.branch false t59107 [(2,t59108),(4,t59109),(7,t59110),(9,t59111)])
theorem t31324_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,5,0,6,0,2] [] [] t31324 = true := by
  dsimp only [t31324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59107_ok,t59108_ok,t59109_ok,t59110_ok,t59111_ok]
  decide +kernel
def t31323 : CertTree := (.conflictDup 0 3 5 7)
theorem t31323_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,5,0,6,0,2] [] [] t31323 = true := by
  decide +kernel
def t31322 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t31322_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,0,6,0,2] [8] [] t31322 = true := by
  decide +kernel
def t31321 : CertTree := (.branch false t59102 [(2,t59103),(3,t59104),(5,t59105),(7,t59106)])
theorem t31321_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,0,6,8,2] [] [] t31321 = true := by
  dsimp only [t31321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59102_ok,t59103_ok,t59104_ok,t59105_ok,t59106_ok]
  decide +kernel
def t31320 : CertTree := (.branch false t59097 [(2,t59098),(3,t59099),(5,t59100),(9,t59101)])
theorem t31320_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,8,6,0,2] [] [] t31320 = true := by
  dsimp only [t31320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59097_ok,t59098_ok,t59099_ok,t59100_ok,t59101_ok]
  decide +kernel
def t31319 : CertTree := (.branch false t59092 [(2,t59093),(3,t59094),(7,t59095),(9,t59096)])
theorem t31319_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,5,0,6,0,2] [] [] t31319 = true := by
  dsimp only [t31319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59092_ok,t59093_ok,t59094_ok,t59095_ok,t59096_ok]
  decide +kernel
def t31318 : CertTree := (.branch false t59087 [(2,t59088),(5,t59089),(7,t59090),(9,t59091)])
theorem t31318_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,5,0,6,0,2] [] [] t31318 = true := by
  dsimp only [t31318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59087_ok,t59088_ok,t59089_ok,t59090_ok,t59091_ok]
  decide +kernel
def t31317 : CertTree := (.branch false t59082 [(3,t59083),(5,t59084),(7,t59085),(9,t59086)])
theorem t31317_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,5,0,6,0,2] [] [] t31317 = true := by
  dsimp only [t31317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59082_ok,t59083_ok,t59084_ok,t59085_ok,t59086_ok]
  decide +kernel
def t31316 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t31316_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,0,6,0,2] [8] [] t31316 = true := by
  decide +kernel
def t31315 : CertTree := (.branch false t59077 [(2,t59078),(4,t59079),(5,t59080),(7,t59081)])
theorem t31315_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,5,0,6,8,2] [] [] t31315 = true := by
  dsimp only [t31315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59077_ok,t59078_ok,t59079_ok,t59080_ok,t59081_ok]
  decide +kernel
def t31314 : CertTree := (.branch false t59072 [(2,t59073),(4,t59074),(5,t59075),(9,t59076)])
theorem t31314_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,5,8,6,0,2] [] [] t31314 = true := by
  dsimp only [t31314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59072_ok,t59073_ok,t59074_ok,t59075_ok,t59076_ok]
  decide +kernel
def t31313 : CertTree := (.branch false t59067 [(2,t59068),(4,t59069),(7,t59070),(9,t59071)])
theorem t31313_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,5,0,6,0,2] [] [] t31313 = true := by
  dsimp only [t31313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59067_ok,t59068_ok,t59069_ok,t59070_ok,t59071_ok]
  decide +kernel
def t31312 : CertTree := (.branch false t59062 [(2,t59063),(5,t59064),(7,t59065),(9,t59066)])
theorem t31312_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,5,0,6,0,2] [] [] t31312 = true := by
  dsimp only [t31312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59062_ok,t59063_ok,t59064_ok,t59065_ok,t59066_ok]
  decide +kernel
def t31311 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t31311_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,5,0,6,0,2] [] [] t31311 = true := by
  decide +kernel
def t31310 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t31310_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,5,0,6,0,2] [8] [] t31310 = true := by
  decide +kernel
def t31309 : CertTree := (.conflictDup 1 3 9 11)
theorem t31309_ok : checkTreeNode 12 85 9 [1,3,7,0,0,0,5,0,6,8,2] [] [] t31309 = true := by
  decide +kernel
def t31308 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c9a268a41852082902),(1,p 0xb5287962108)] [])
theorem t31308_ok : checkTreeNode 12 85 9 [1,3,7,0,0,0,5,8,6,0,2] [] [] t31308 = true := by
  decide +kernel
def t31307 : CertTree := (.branch false t59057 [(3,t59058),(4,t59059),(7,t59060),(9,t59061)])
theorem t31307_ok : checkTreeNode 12 85 9 [1,3,7,0,0,8,5,0,6,0,2] [] [] t31307 = true := by
  dsimp only [t31307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59057_ok,t59058_ok,t59059_ok,t59060_ok,t59061_ok]
  decide +kernel
def t31306 : CertTree := (.branch false t59052 [(3,t59053),(5,t59054),(7,t59055),(9,t59056)])
theorem t31306_ok : checkTreeNode 12 85 9 [1,3,7,0,8,0,5,0,6,0,2] [] [] t31306 = true := by
  dsimp only [t31306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59052_ok,t59053_ok,t59054_ok,t59055_ok,t59056_ok]
  decide +kernel
def t31305 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t31305_ok : checkTreeNode 12 85 9 [1,3,7,8,0,0,5,0,6,0,2] [] [] t31305 = true := by
  decide +kernel
def t31304 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t31304_ok : checkTreeNode 12 85 9 [1,3,7,0,0,0,5,0,6,0,2] [8] [] t31304 = true := by
  decide +kernel
def t15616 : CertTree := (.branch false t31328 [(2,t31329),(3,t31330),(4,t31331),(5,t31332),(7,t31333)])
theorem t15616_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,0,6,7,2] [] [] t15616 = true := by
  dsimp only [t15616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31328_ok,t31329_ok,t31330_ok,t31331_ok,t31332_ok,t31333_ok]
  decide +kernel
def t15615 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t15615_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,7,6,0,2] [] [] t15615 = true := by
  decide +kernel
def t15614 : CertTree := (.branch false t31322 [(2,t31323),(3,t31324),(4,t31325),(7,t31326),(9,t31327)])
theorem t15614_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,5,0,6,0,2] [] [] t15614 = true := by
  dsimp only [t15614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31322_ok,t31323_ok,t31324_ok,t31325_ok,t31326_ok,t31327_ok]
  decide +kernel
def t15613 : CertTree := (.branch false t31316 [(2,t31317),(3,t31318),(5,t31319),(7,t31320),(9,t31321)])
theorem t15613_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,5,0,6,0,2] [] [] t15613 = true := by
  dsimp only [t15613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31316_ok,t31317_ok,t31318_ok,t31319_ok,t31320_ok,t31321_ok]
  decide +kernel
def t15612 : CertTree := (.branch false t31310 [(2,t31311),(4,t31312),(5,t31313),(7,t31314),(9,t31315)])
theorem t15612_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,5,0,6,0,2] [] [] t15612 = true := by
  dsimp only [t15612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31310_ok,t31311_ok,t31312_ok,t31313_ok,t31314_ok,t31315_ok]
  decide +kernel
def t15611 : CertTree := (.branch false t31304 [(3,t31305),(4,t31306),(5,t31307),(7,t31308),(9,t31309)])
theorem t15611_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,5,0,6,0,2] [] [] t15611 = true := by
  dsimp only [t15611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31304_ok,t31305_ok,t31306_ok,t31307_ok,t31308_ok,t31309_ok]
  decide +kernel
def t15610 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t15610_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,0,6,0,2] [7] [] t15610 = true := by
  decide +kernel
def t7233 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t7233_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,5,0,0,2] [6] [] t7233 = true := by
  decide +kernel
def t7231 : CertTree := (.branch false t15610 [(2,t15611),(3,t15612),(4,t15613),(5,t15614),(7,t15615),(9,t15616)])
theorem t7231_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,0,6,0,2] [] [] t7231 = true := by
  dsimp only [t7231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15610_ok,t15611_ok,t15612_ok,t15613_ok,t15614_ok,t15615_ok,t15616_ok]
  decide +kernel
end Pure12L85
