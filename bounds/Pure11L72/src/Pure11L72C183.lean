import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224045 : CertTree := (.conflictDup 1 3 7 10)
theorem t224045_ok : checkTreeNode 11 72 15 [5,1,14,2,10,13,9,8,3,4] [] [] t224045 = true := by
  decide +kernel
def t224044 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224044_ok : checkTreeNode 11 72 15 [5,1,0,2,10,13,9,8,3,4] [14] [] t224044 = true := by
  decide +kernel
def t224043 : CertTree := (.conflictDup 2 4 7 10)
theorem t224043_ok : checkTreeNode 11 72 15 [5,1,14,2,11,10,8,9,3,4] [] [] t224043 = true := by
  decide +kernel
def t224042 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224042_ok : checkTreeNode 11 72 15 [5,1,0,2,11,10,8,9,3,4] [14] [] t224042 = true := by
  decide +kernel
def t224041 : CertTree := (.conflictDup 2 4 7 10)
theorem t224041_ok : checkTreeNode 11 72 15 [5,1,14,2,8,11,13,9,3,4] [] [] t224041 = true := by
  decide +kernel
def t224040 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224040_ok : checkTreeNode 11 72 15 [5,1,0,2,8,11,13,9,3,4] [14] [] t224040 = true := by
  decide +kernel
def t215729 : CertTree := (.branch false t224044 [(2,t224045)])
theorem t215729_ok : checkTreeNode 11 72 14 [5,1,0,2,10,13,9,8,3,4] [] [] t215729 = true := by
  dsimp only [t215729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224044_ok,t224045_ok]
  decide +kernel
def t215728 : CertTree := (.conflictDup 2 4 7 10)
theorem t215728_ok : checkTreeNode 11 72 14 [5,1,13,2,10,0,9,8,3,4] [] [] t215728 = true := by
  decide +kernel
def t215727 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215727_ok : checkTreeNode 11 72 14 [5,1,0,2,10,0,9,8,3,4] [13] [] t215727 = true := by
  decide +kernel
def t215726 : CertTree := (.conflictDup 3 6 6 8)
theorem t215726_ok : checkTreeNode 11 72 14 [5,1,0,2,10,9,13,8,3,4] [] [] t215726 = true := by
  decide +kernel
def t215725 : CertTree := (.conflictDup 2 4 7 10)
theorem t215725_ok : checkTreeNode 11 72 14 [5,1,13,2,10,9,0,8,3,4] [] [] t215725 = true := by
  decide +kernel
def t215724 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t215724_ok : checkTreeNode 11 72 14 [5,1,0,2,10,9,0,8,3,4] [13] [] t215724 = true := by
  decide +kernel
def t215723 : CertTree := (.branch false t224042 [(2,t224043)])
theorem t215723_ok : checkTreeNode 11 72 14 [5,1,0,2,11,10,8,9,3,4] [] [] t215723 = true := by
  dsimp only [t215723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224042_ok,t224043_ok]
  decide +kernel
def t215722 : CertTree := (.conflictDup 3 6 6 9)
theorem t215722_ok : checkTreeNode 11 72 14 [5,1,0,2,8,13,11,9,3,4] [] [] t215722 = true := by
  decide +kernel
def t215721 : CertTree := (.conflictDup 1 4 7 10)
theorem t215721_ok : checkTreeNode 11 72 14 [5,1,13,2,8,0,11,9,3,4] [] [] t215721 = true := by
  decide +kernel
def t215720 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215720_ok : checkTreeNode 11 72 14 [5,1,0,2,8,0,11,9,3,4] [13] [] t215720 = true := by
  decide +kernel
def t215719 : CertTree := (.branch false t224040 [(2,t224041)])
theorem t215719_ok : checkTreeNode 11 72 14 [5,1,0,2,8,11,13,9,3,4] [] [] t215719 = true := by
  dsimp only [t215719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224040_ok,t224041_ok]
  decide +kernel
def t215718 : CertTree := (.conflictDup 1 4 7 10)
theorem t215718_ok : checkTreeNode 11 72 14 [5,1,13,2,8,11,0,9,3,4] [] [] t215718 = true := by
  decide +kernel
def t215717 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t215717_ok : checkTreeNode 11 72 14 [5,1,0,2,8,11,0,9,3,4] [13] [] t215717 = true := by
  decide +kernel
def t215716 : CertTree := (.conflictDup 1 3 7 9)
theorem t215716_ok : checkTreeNode 11 72 14 [5,1,13,2,8,9,12,11,3,4] [] [] t215716 = true := by
  decide +kernel
def t215715 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215715_ok : checkTreeNode 11 72 14 [5,1,0,2,8,9,12,11,3,4] [13] [] t215715 = true := by
  decide +kernel
def t198975 : CertTree := (.conflictDup 3 6 6 10)
theorem t198975_ok : checkTreeNode 11 72 13 [5,1,0,2,12,10,9,8,3,4] [] [] t198975 = true := by
  decide +kernel
def t198974 : CertTree := (.conflictDup 1 4 7 10)
theorem t198974_ok : checkTreeNode 11 72 13 [5,1,12,2,0,10,9,8,3,4] [] [] t198974 = true := by
  decide +kernel
def t198973 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198973_ok : checkTreeNode 11 72 13 [5,1,0,2,0,10,9,8,3,4] [12] [] t198973 = true := by
  decide +kernel
def t198972 : CertTree := (.branch false t215727 [(2,t215728),(5,t215729)])
theorem t198972_ok : checkTreeNode 11 72 13 [5,1,0,2,10,0,9,8,3,4] [] [] t198972 = true := by
  dsimp only [t198972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215727_ok,t215728_ok,t215729_ok]
  decide +kernel
def t198971 : CertTree := (.conflictDup 4 6 6 9)
theorem t198971_ok : checkTreeNode 11 72 13 [5,1,0,2,12,9,10,8,3,4] [] [] t198971 = true := by
  decide +kernel
def t198970 : CertTree := (.conflictDup 1 4 7 10)
theorem t198970_ok : checkTreeNode 11 72 13 [5,1,12,2,0,9,10,8,3,4] [] [] t198970 = true := by
  decide +kernel
def t198969 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198969_ok : checkTreeNode 11 72 13 [5,1,0,2,0,9,10,8,3,4] [12] [] t198969 = true := by
  decide +kernel
def t198968 : CertTree := (.branch false t215724 [(2,t215725),(6,t215726)])
theorem t198968_ok : checkTreeNode 11 72 13 [5,1,0,2,10,9,0,8,3,4] [] [] t198968 = true := by
  dsimp only [t198968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215724_ok,t215725_ok,t215726_ok]
  decide +kernel
def t198967 : CertTree := (.advance 3 5 t215723)
theorem t198967_ok : checkTreeNode 11 72 13 [5,1,0,2,11,10,8,9,3,4] [] [] t198967 = true := by
  dsimp only [t198967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215723_ok]
  decide +kernel
def t198966 : CertTree := (.conflictDup 4 6 6 9)
theorem t198966_ok : checkTreeNode 11 72 13 [5,1,0,2,9,12,8,10,3,4] [] [] t198966 = true := by
  decide +kernel
def t198965 : CertTree := (.conflictDup 1 3 7 9)
theorem t198965_ok : checkTreeNode 11 72 13 [5,1,12,2,9,0,8,10,3,4] [] [] t198965 = true := by
  decide +kernel
def t198964 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198964_ok : checkTreeNode 11 72 13 [5,1,0,2,9,0,8,10,3,4] [12] [] t198964 = true := by
  decide +kernel
def t198963 : CertTree := (.conflictDup 4 6 7 10)
theorem t198963_ok : checkTreeNode 11 72 13 [5,1,0,2,9,10,8,12,3,4] [] [] t198963 = true := by
  decide +kernel
def t198962 : CertTree := (.conflictDup 0 3 5 7)
theorem t198962_ok : checkTreeNode 11 72 13 [5,1,12,2,9,10,8,0,3,4] [] [] t198962 = true := by
  decide +kernel
def t198961 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198961_ok : checkTreeNode 11 72 13 [5,1,0,2,9,10,8,0,3,4] [12] [] t198961 = true := by
  decide +kernel
def t198960 : CertTree := (.conflictDup 3 6 7 10)
theorem t198960_ok : checkTreeNode 11 72 13 [5,1,0,2,9,8,10,12,3,4] [] [] t198960 = true := by
  decide +kernel
def t198959 : CertTree := (.conflictDup 0 3 5 7)
theorem t198959_ok : checkTreeNode 11 72 13 [5,1,12,2,9,8,10,0,3,4] [] [] t198959 = true := by
  decide +kernel
def t198958 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198958_ok : checkTreeNode 11 72 13 [5,1,0,2,9,8,10,0,3,4] [12] [] t198958 = true := by
  decide +kernel
def t198957 : CertTree := (.branch false t215720 [(2,t215721),(5,t215722)])
theorem t198957_ok : checkTreeNode 11 72 13 [5,1,0,2,8,0,11,9,3,4] [] [] t198957 = true := by
  dsimp only [t198957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215720_ok,t215721_ok,t215722_ok]
  decide +kernel
def t198956 : CertTree := (.branch false t215717 [(2,t215718),(6,t215719)])
theorem t198956_ok : checkTreeNode 11 72 13 [5,1,0,2,8,11,0,9,3,4] [] [] t198956 = true := by
  dsimp only [t198956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215717_ok,t215718_ok,t215719_ok]
  decide +kernel
def t198955 : CertTree := (.conflictDup 4 6 6 8)
theorem t198955_ok : checkTreeNode 11 72 13 [5,1,0,2,8,12,9,11,3,4] [] [] t198955 = true := by
  decide +kernel
def t198954 : CertTree := (.conflictDup 0 3 7 10)
theorem t198954_ok : checkTreeNode 11 72 13 [5,1,12,2,8,0,9,11,3,4] [] [] t198954 = true := by
  decide +kernel
def t198953 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198953_ok : checkTreeNode 11 72 13 [5,1,0,2,8,0,9,11,3,4] [12] [] t198953 = true := by
  decide +kernel
def t198952 : CertTree := (.conflictDup 4 6 7 10)
theorem t198952_ok : checkTreeNode 11 72 13 [5,1,0,2,8,11,9,12,3,4] [] [] t198952 = true := by
  decide +kernel
def t198951 : CertTree := (.conflictDup 0 4 5 7)
theorem t198951_ok : checkTreeNode 11 72 13 [5,1,12,2,8,11,9,0,3,4] [] [] t198951 = true := by
  decide +kernel
def t198950 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198950_ok : checkTreeNode 11 72 13 [5,1,0,2,8,11,9,0,3,4] [12] [] t198950 = true := by
  decide +kernel
def t198949 : CertTree := (.branch false t215715 [(2,t215716)])
theorem t198949_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,12,11,3,4] [] [] t198949 = true := by
  dsimp only [t198949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215715_ok,t215716_ok]
  decide +kernel
def t198948 : CertTree := (.conflictDup 0 3 7 10)
theorem t198948_ok : checkTreeNode 11 72 13 [5,1,12,2,8,9,0,11,3,4] [] [] t198948 = true := by
  decide +kernel
def t198947 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198947_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,0,11,3,4] [12] [] t198947 = true := by
  decide +kernel
def t198946 : CertTree := (.conflictDup 3 6 7 10)
theorem t198946_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,11,12,3,4] [] [] t198946 = true := by
  decide +kernel
def t198945 : CertTree := (.conflictDup 0 4 5 7)
theorem t198945_ok : checkTreeNode 11 72 13 [5,1,12,2,8,9,11,0,3,4] [] [] t198945 = true := by
  decide +kernel
def t198944 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198944_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,11,0,3,4] [12] [] t198944 = true := by
  decide +kernel
def t171529 : CertTree := (.branch false t198973 [(2,t198974),(4,t198975)])
theorem t171529_ok : checkTreeNode 11 72 12 [5,1,0,2,0,10,9,8,3,4] [] [] t171529 = true := by
  dsimp only [t171529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198973_ok,t198974_ok,t198975_ok]
  decide +kernel
def t171528 : CertTree := (.advance 3 5 t198972)
theorem t171528_ok : checkTreeNode 11 72 12 [5,1,0,2,10,0,9,8,3,4] [] [] t171528 = true := by
  dsimp only [t171528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198972_ok]
  decide +kernel
def t171527 : CertTree := (.branch false t198969 [(2,t198970),(4,t198971)])
theorem t171527_ok : checkTreeNode 11 72 12 [5,1,0,2,0,9,10,8,3,4] [] [] t171527 = true := by
  dsimp only [t171527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198969_ok,t198970_ok,t198971_ok]
  decide +kernel
def t171526 : CertTree := (.advance 3 5 t198968)
theorem t171526_ok : checkTreeNode 11 72 12 [5,1,0,2,10,9,0,8,3,4] [] [] t171526 = true := by
  dsimp only [t171526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198968_ok]
  decide +kernel
def t171525 : CertTree := (.advance 7 9 t198967)
theorem t171525_ok : checkTreeNode 11 72 12 [5,1,0,2,11,10,8,9,3,4] [] [] t171525 = true := by
  dsimp only [t171525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198967_ok]
  decide +kernel
def t171524 : CertTree := (.conflictDup 1 3 7 9)
theorem t171524_ok : checkTreeNode 11 72 12 [5,1,11,2,0,10,8,9,3,4] [] [] t171524 = true := by
  decide +kernel
def t171523 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171523_ok : checkTreeNode 11 72 12 [5,1,0,2,0,10,8,9,3,4] [11] [] t171523 = true := by
  decide +kernel
def t171522 : CertTree := (.conflictDup 4 6 6 8)
theorem t171522_ok : checkTreeNode 11 72 12 [5,1,0,2,10,9,8,11,3,4] [] [] t171522 = true := by
  decide +kernel
def t171521 : CertTree := (.conflictDup 0 3 5 7)
theorem t171521_ok : checkTreeNode 11 72 12 [5,1,11,2,10,9,8,0,3,4] [] [] t171521 = true := by
  decide +kernel
def t171520 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171520_ok : checkTreeNode 11 72 12 [5,1,0,2,10,9,8,0,3,4] [11] [] t171520 = true := by
  decide +kernel
def t171519 : CertTree := (.branch false t198964 [(2,t198965),(5,t198966)])
theorem t171519_ok : checkTreeNode 11 72 12 [5,1,0,2,9,0,8,10,3,4] [] [] t171519 = true := by
  dsimp only [t171519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198964_ok,t198965_ok,t198966_ok]
  decide +kernel
def t171518 : CertTree := (.branch false t198961 [(2,t198962),(7,t198963)])
theorem t171518_ok : checkTreeNode 11 72 12 [5,1,0,2,9,10,8,0,3,4] [] [] t171518 = true := by
  dsimp only [t171518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198961_ok,t198962_ok,t198963_ok]
  decide +kernel
def t171517 : CertTree := (.conflictDup 4 6 6 8)
theorem t171517_ok : checkTreeNode 11 72 12 [5,1,0,2,11,8,10,9,3,4] [] [] t171517 = true := by
  decide +kernel
def t171516 : CertTree := (.conflictDup 1 3 7 9)
theorem t171516_ok : checkTreeNode 11 72 12 [5,1,11,2,0,8,10,9,3,4] [] [] t171516 = true := by
  decide +kernel
def t171515 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171515_ok : checkTreeNode 11 72 12 [5,1,0,2,0,8,10,9,3,4] [11] [] t171515 = true := by
  decide +kernel
def t171514 : CertTree := (.conflictDup 4 6 7 10)
theorem t171514_ok : checkTreeNode 11 72 12 [5,1,0,2,10,8,9,11,3,4] [] [] t171514 = true := by
  decide +kernel
def t171513 : CertTree := (.conflictDup 0 3 5 7)
theorem t171513_ok : checkTreeNode 11 72 12 [5,1,11,2,10,8,9,0,3,4] [] [] t171513 = true := by
  decide +kernel
def t171512 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171512_ok : checkTreeNode 11 72 12 [5,1,0,2,10,8,9,0,3,4] [11] [] t171512 = true := by
  decide +kernel
def t171511 : CertTree := (.branch false t198958 [(2,t198959),(7,t198960)])
theorem t171511_ok : checkTreeNode 11 72 12 [5,1,0,2,9,8,10,0,3,4] [] [] t171511 = true := by
  dsimp only [t171511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198958_ok,t198959_ok,t198960_ok]
  decide +kernel
def t171510 : CertTree := (.advance 7 9 t198957)
theorem t171510_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,11,9,3,4] [] [] t171510 = true := by
  dsimp only [t171510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198957_ok]
  decide +kernel
def t171509 : CertTree := (.advance 7 9 t198956)
theorem t171509_ok : checkTreeNode 11 72 12 [5,1,0,2,8,11,0,9,3,4] [] [] t171509 = true := by
  dsimp only [t171509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198956_ok]
  decide +kernel
def t171508 : CertTree := (.conflictDup 1 3 7 9)
theorem t171508_ok : checkTreeNode 11 72 12 [5,1,11,2,8,0,0,9,3,4] [] [] t171508 = true := by
  decide +kernel
def t171507 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171507_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,0,9,3,4] [11] [] t171507 = true := by
  decide +kernel
def t171506 : CertTree := (.branch false t198953 [(2,t198954),(5,t198955)])
theorem t171506_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,9,11,3,4] [] [] t171506 = true := by
  dsimp only [t171506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198953_ok,t198954_ok,t198955_ok]
  decide +kernel
def t171505 : CertTree := (.branch false t198950 [(2,t198951),(7,t198952)])
theorem t171505_ok : checkTreeNode 11 72 12 [5,1,0,2,8,11,9,0,3,4] [] [] t171505 = true := by
  dsimp only [t171505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198950_ok,t198951_ok,t198952_ok]
  decide +kernel
def t171504 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t171504_ok : checkTreeNode 11 72 12 [5,1,11,2,8,0,9,0,3,4] [] [] t171504 = true := by
  decide +kernel
def t171503 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t171503_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,9,0,3,4] [11] [] t171503 = true := by
  decide +kernel
def t171502 : CertTree := (.branch false t198947 [(2,t198948),(6,t198949)])
theorem t171502_ok : checkTreeNode 11 72 12 [5,1,0,2,8,9,0,11,3,4] [] [] t171502 = true := by
  dsimp only [t171502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198947_ok,t198948_ok,t198949_ok]
  decide +kernel
def t171501 : CertTree := (.branch false t198944 [(2,t198945),(7,t198946)])
theorem t171501_ok : checkTreeNode 11 72 12 [5,1,0,2,8,9,11,0,3,4] [] [] t171501 = true := by
  dsimp only [t171501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198944_ok,t198945_ok,t198946_ok]
  decide +kernel
def t171500 : CertTree := (.conflictDup 0 3 4 6)
theorem t171500_ok : checkTreeNode 11 72 12 [5,1,11,2,8,9,0,0,3,4] [] [] t171500 = true := by
  decide +kernel
def t171499 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171499_ok : checkTreeNode 11 72 12 [5,1,0,2,8,9,0,0,3,4] [11] [] t171499 = true := by
  decide +kernel
def t136074 : CertTree := (.advance 7 9 t171529)
theorem t136074_ok : checkTreeNode 11 72 11 [5,1,0,2,0,10,9,8,3,4] [] [] t136074 = true := by
  dsimp only [t136074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171529_ok]
  decide +kernel
def t136073 : CertTree := (.advance 7 9 t171528)
theorem t136073_ok : checkTreeNode 11 72 11 [5,1,0,2,10,0,9,8,3,4] [] [] t136073 = true := by
  dsimp only [t136073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171528_ok]
  decide +kernel
def t136072 : CertTree := (.conflictDup 1 3 7 9)
theorem t136072_ok : checkTreeNode 11 72 11 [5,1,10,2,0,0,9,8,3,4] [] [] t136072 = true := by
  decide +kernel
def t136071 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136071_ok : checkTreeNode 11 72 11 [5,1,0,2,0,0,9,8,3,4] [10] [] t136071 = true := by
  decide +kernel
def t136070 : CertTree := (.advance 7 9 t171527)
theorem t136070_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,10,8,3,4] [] [] t136070 = true := by
  dsimp only [t136070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171527_ok]
  decide +kernel
def t136069 : CertTree := (.advance 7 9 t171526)
theorem t136069_ok : checkTreeNode 11 72 11 [5,1,0,2,10,9,0,8,3,4] [] [] t136069 = true := by
  dsimp only [t136069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171526_ok]
  decide +kernel
def t136068 : CertTree := (.conflictDup 1 3 7 9)
theorem t136068_ok : checkTreeNode 11 72 11 [5,1,10,2,0,9,0,8,3,4] [] [] t136068 = true := by
  decide +kernel
def t136067 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136067_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,0,8,3,4] [10] [] t136067 = true := by
  decide +kernel
def t136066 : CertTree := (.branch false t171523 [(2,t171524),(4,t171525)])
theorem t136066_ok : checkTreeNode 11 72 11 [5,1,0,2,0,10,8,9,3,4] [] [] t136066 = true := by
  dsimp only [t136066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171523_ok,t171524_ok,t171525_ok]
  decide +kernel
def t136065 : CertTree := (.conflictDup 3 5 7 9)
theorem t136065_ok : checkTreeNode 11 72 11 [5,1,0,2,10,0,8,9,3,4] [] [] t136065 = true := by
  decide +kernel
def t136064 : CertTree := (.conflictDup 0 3 7 10)
theorem t136064_ok : checkTreeNode 11 72 11 [5,1,10,2,0,0,8,9,3,4] [] [] t136064 = true := by
  decide +kernel
def t136063 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136063_ok : checkTreeNode 11 72 11 [5,1,0,2,0,0,8,9,3,4] [10] [] t136063 = true := by
  decide +kernel
def t136062 : CertTree := (.conflictDup 5 7 7 10)
theorem t136062_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,8,10,3,4] [] [] t136062 = true := by
  decide +kernel
def t136061 : CertTree := (.branch false t171520 [(2,t171521),(7,t171522)])
theorem t136061_ok : checkTreeNode 11 72 11 [5,1,0,2,10,9,8,0,3,4] [] [] t136061 = true := by
  dsimp only [t136061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171520_ok,t171521_ok,t171522_ok]
  decide +kernel
def t136060 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t136060_ok : checkTreeNode 11 72 11 [5,1,10,2,0,9,8,0,3,4] [] [] t136060 = true := by
  decide +kernel
def t136059 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136059_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,8,0,3,4] [10] [] t136059 = true := by
  decide +kernel
def t136058 : CertTree := (.advance 3 5 t171519)
theorem t136058_ok : checkTreeNode 11 72 11 [5,1,0,2,9,0,8,10,3,4] [] [] t136058 = true := by
  dsimp only [t136058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171519_ok]
  decide +kernel
def t136057 : CertTree := (.advance 3 5 t171518)
theorem t136057_ok : checkTreeNode 11 72 11 [5,1,0,2,9,10,8,0,3,4] [] [] t136057 = true := by
  dsimp only [t136057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171518_ok]
  decide +kernel
def t136056 : CertTree := (.conflictDup 1 3 3 5)
theorem t136056_ok : checkTreeNode 11 72 11 [5,1,10,2,9,0,8,0,3,4] [] [] t136056 = true := by
  decide +kernel
def t136055 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136055_ok : checkTreeNode 11 72 11 [5,1,0,2,9,0,8,0,3,4] [10] [] t136055 = true := by
  decide +kernel
def t136054 : CertTree := (.branch false t171515 [(2,t171516),(4,t171517)])
theorem t136054_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,10,9,3,4] [] [] t136054 = true := by
  dsimp only [t136054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171515_ok,t171516_ok,t171517_ok]
  decide +kernel
def t136053 : CertTree := (.conflictDup 3 5 7 9)
theorem t136053_ok : checkTreeNode 11 72 11 [5,1,0,2,10,8,0,9,3,4] [] [] t136053 = true := by
  decide +kernel
def t136052 : CertTree := (.conflictDup 0 3 7 10)
theorem t136052_ok : checkTreeNode 11 72 11 [5,1,10,2,0,8,0,9,3,4] [] [] t136052 = true := by
  decide +kernel
def t136051 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136051_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,0,9,3,4] [10] [] t136051 = true := by
  decide +kernel
def t136050 : CertTree := (.conflictDup 5 7 7 10)
theorem t136050_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,9,10,3,4] [] [] t136050 = true := by
  decide +kernel
def t136049 : CertTree := (.branch false t171512 [(2,t171513),(7,t171514)])
theorem t136049_ok : checkTreeNode 11 72 11 [5,1,0,2,10,8,9,0,3,4] [] [] t136049 = true := by
  dsimp only [t136049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171512_ok,t171513_ok,t171514_ok]
  decide +kernel
def t136048 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t136048_ok : checkTreeNode 11 72 11 [5,1,10,2,0,8,9,0,3,4] [] [] t136048 = true := by
  decide +kernel
def t136047 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136047_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,9,0,3,4] [10] [] t136047 = true := by
  decide +kernel
def t136046 : CertTree := (.conflictDup 4 6 7 10)
theorem t136046_ok : checkTreeNode 11 72 11 [5,1,0,2,9,8,0,10,3,4] [] [] t136046 = true := by
  decide +kernel
def t136045 : CertTree := (.advance 3 5 t171511)
theorem t136045_ok : checkTreeNode 11 72 11 [5,1,0,2,9,8,10,0,3,4] [] [] t136045 = true := by
  dsimp only [t136045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171511_ok]
  decide +kernel
def t136044 : CertTree := (.conflictDup 1 3 3 5)
theorem t136044_ok : checkTreeNode 11 72 11 [5,1,10,2,9,8,0,0,3,4] [] [] t136044 = true := by
  decide +kernel
def t136043 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136043_ok : checkTreeNode 11 72 11 [5,1,0,2,9,8,0,0,3,4] [10] [] t136043 = true := by
  decide +kernel
def t136042 : CertTree := (.branch false t171507 [(2,t171508),(5,t171509),(6,t171510)])
theorem t136042_ok : checkTreeNode 11 72 11 [5,1,0,2,8,0,0,9,3,4] [] [] t136042 = true := by
  dsimp only [t136042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171507_ok,t171508_ok,t171509_ok,t171510_ok]
  decide +kernel
def t136041 : CertTree := (.branch false t171503 [(2,t171504),(5,t171505),(7,t171506)])
theorem t136041_ok : checkTreeNode 11 72 11 [5,1,0,2,8,0,9,0,3,4] [] [] t136041 = true := by
  dsimp only [t136041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171503_ok,t171504_ok,t171505_ok,t171506_ok]
  decide +kernel
def t136040 : CertTree := (.branch false t171499 [(2,t171500),(6,t171501),(7,t171502)])
theorem t136040_ok : checkTreeNode 11 72 11 [5,1,0,2,8,9,0,0,3,4] [] [] t136040 = true := by
  dsimp only [t136040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171499_ok,t171500_ok,t171501_ok,t171502_ok]
  decide +kernel
def t97234 : CertTree := (.branch false t136071 [(2,t136072),(4,t136073),(5,t136074)])
theorem t97234_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,9,8,3,4] [] [] t97234 = true := by
  dsimp only [t97234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136071_ok,t136072_ok,t136073_ok,t136074_ok]
  decide +kernel
def t97233 : CertTree := (.branch false t136067 [(2,t136068),(4,t136069),(6,t136070)])
theorem t97233_ok : checkTreeNode 11 72 10 [5,1,0,2,0,9,0,8,3,4] [] [] t97233 = true := by
  dsimp only [t97233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136067_ok,t136068_ok,t136069_ok,t136070_ok]
  decide +kernel
def t97232 : CertTree := (.conflictDup 3 5 7 9)
theorem t97232_ok : checkTreeNode 11 72 10 [5,1,0,2,9,0,0,8,3,4] [] [] t97232 = true := by
  decide +kernel
def t97231 : CertTree := (.conflictDup 0 3 7 10)
theorem t97231_ok : checkTreeNode 11 72 10 [5,1,9,2,0,0,0,8,3,4] [] [] t97231 = true := by
  decide +kernel
def t97230 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t97230_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,0,8,3,4] [9] [] t97230 = true := by
  decide +kernel
def t97229 : CertTree := (.branch false t136063 [(2,t136064),(4,t136065),(5,t136066)])
theorem t97229_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,8,9,3,4] [] [] t97229 = true := by
  dsimp only [t97229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136063_ok,t136064_ok,t136065_ok,t136066_ok]
  decide +kernel
def t97228 : CertTree := (.branch false t136059 [(2,t136060),(4,t136061),(7,t136062)])
theorem t97228_ok : checkTreeNode 11 72 10 [5,1,0,2,0,9,8,0,3,4] [] [] t97228 = true := by
  dsimp only [t97228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136059_ok,t136060_ok,t136061_ok,t136062_ok]
  decide +kernel
def t97227 : CertTree := (.branch false t136055 [(2,t136056),(5,t136057),(7,t136058)])
theorem t97227_ok : checkTreeNode 11 72 10 [5,1,0,2,9,0,8,0,3,4] [] [] t97227 = true := by
  dsimp only [t97227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136055_ok,t136056_ok,t136057_ok,t136058_ok]
  decide +kernel
def t97226 : CertTree := (.dual 2 [(2,p 0x21081a294a)] [])
theorem t97226_ok : checkTreeNode 11 72 10 [5,1,9,2,0,0,8,0,3,4] [] [] t97226 = true := by
  decide +kernel
def t97225 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97225_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,8,0,3,4] [9] [] t97225 = true := by
  decide +kernel
def t97224 : CertTree := (.branch false t136051 [(2,t136052),(4,t136053),(6,t136054)])
theorem t97224_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,0,9,3,4] [] [] t97224 = true := by
  dsimp only [t97224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136051_ok,t136052_ok,t136053_ok,t136054_ok]
  decide +kernel
def t97223 : CertTree := (.branch false t136047 [(2,t136048),(4,t136049),(7,t136050)])
theorem t97223_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,9,0,3,4] [] [] t97223 = true := by
  dsimp only [t97223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136047_ok,t136048_ok,t136049_ok,t136050_ok]
  decide +kernel
def t97222 : CertTree := (.branch false t136043 [(2,t136044),(6,t136045),(7,t136046)])
theorem t97222_ok : checkTreeNode 11 72 10 [5,1,0,2,9,8,0,0,3,4] [] [] t97222 = true := by
  dsimp only [t97222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136043_ok,t136044_ok,t136045_ok,t136046_ok]
  decide +kernel
def t97221 : CertTree := (.dual 2 [(2,p 0x44739c294a)] [])
theorem t97221_ok : checkTreeNode 11 72 10 [5,1,9,2,0,8,0,0,3,4] [] [] t97221 = true := by
  decide +kernel
def t97220 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97220_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,0,0,3,4] [9] [] t97220 = true := by
  decide +kernel
def t97219 : CertTree := (.advance 3 5 t136042)
theorem t97219_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,0,9,3,4] [] [] t97219 = true := by
  dsimp only [t97219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136042_ok]
  decide +kernel
def t97218 : CertTree := (.advance 3 5 t136041)
theorem t97218_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,9,0,3,4] [] [] t97218 = true := by
  dsimp only [t97218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136041_ok]
  decide +kernel
def t97217 : CertTree := (.advance 3 5 t136040)
theorem t97217_ok : checkTreeNode 11 72 10 [5,1,0,2,8,9,0,0,3,4] [] [] t97217 = true := by
  dsimp only [t97217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136040_ok]
  decide +kernel
def t97216 : CertTree := (.conflictDup 1 3 3 5)
theorem t97216_ok : checkTreeNode 11 72 10 [5,1,9,2,8,0,0,0,3,4] [] [] t97216 = true := by
  decide +kernel
def t97215 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97215_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,0,0,3,4] [9] [] t97215 = true := by
  decide +kernel
def t59541 : CertTree := (.branch false t97230 [(2,t97231),(4,t97232),(5,t97233),(6,t97234)])
theorem t59541_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,0,8,3,4] [] [] t59541 = true := by
  dsimp only [t59541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97230_ok,t97231_ok,t97232_ok,t97233_ok,t97234_ok]
  decide +kernel
def t59540 : CertTree := (.branch false t97225 [(2,t97226),(4,t97227),(5,t97228),(7,t97229)])
theorem t59540_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,8,0,3,4] [] [] t59540 = true := by
  dsimp only [t59540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97225_ok,t97226_ok,t97227_ok,t97228_ok,t97229_ok]
  decide +kernel
def t59539 : CertTree := (.branch false t97220 [(2,t97221),(4,t97222),(6,t97223),(7,t97224)])
theorem t59539_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,0,0,3,4] [] [] t59539 = true := by
  dsimp only [t59539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97220_ok,t97221_ok,t97222_ok,t97223_ok,t97224_ok]
  decide +kernel
def t59538 : CertTree := (.branch false t97215 [(2,t97216),(5,t97217),(6,t97218),(7,t97219)])
theorem t59538_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,0,0,3,4] [] [] t59538 = true := by
  dsimp only [t59538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97215_ok,t97216_ok,t97217_ok,t97218_ok,t97219_ok]
  decide +kernel
def t59537 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t59537_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,0,0,3,4] [] [] t59537 = true := by
  decide +kernel
def t59536 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59536_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,0,0,3,4] [8] [] t59536 = true := by
  decide +kernel
def t30307 : CertTree := (.branch false t59536 [(2,t59537),(4,t59538),(5,t59539),(6,t59540),(7,t59541)])
theorem t30307_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,0,0,3,4] [] [] t30307 = true := by
  dsimp only [t30307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59536_ok,t59537_ok,t59538_ok,t59539_ok,t59540_ok,t59541_ok]
  decide +kernel
def t12485 : CertTree := (.dual 30 [(1,p 0x1544729068a310b),(2,p 0x113c62905883109),(2,p 0xf3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t12485_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,5,6,3,4] [] [] t12485 = true := by
  decide +kernel
def t12484 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t12484_ok : checkTreeNode 11 72 7 [0,1,0,2,0,6,5,0,3,4] [] [] t12484 = true := by
  decide +kernel
def t12483 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t12483_ok : checkTreeNode 11 72 7 [0,1,0,2,6,0,5,0,3,4] [] [] t12483 = true := by
  decide +kernel
def t12482 : CertTree := (.conflictDup 1 3 8 10)
theorem t12482_ok : checkTreeNode 11 72 7 [0,1,6,2,0,0,5,0,3,4] [] [] t12482 = true := by
  decide +kernel
def t12481 : CertTree := (.conflictDup 0 2 8 10)
theorem t12481_ok : checkTreeNode 11 72 7 [6,1,0,2,0,0,5,0,3,4] [] [] t12481 = true := by
  decide +kernel
def t12480 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t12480_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,5,0,3,4] [6] [] t12480 = true := by
  decide +kernel
def t12479 : CertTree := (.dual 10001 [(769,p 0x2a49cc3462904883107),(1539,p 0x2239cc3462904883105),(769,p 0xa5285),(1538,p 0x5)] [])
theorem t12479_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,0,6,3,4] [] [] t12479 = true := by
  decide +kernel
def t12478 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t12478_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,6,0,3,4] [] [] t12478 = true := by
  decide +kernel
def t12477 : CertTree := (.dual 10002 [(370,p 0x55524e610728839068c310d),(618,p 0x55520e60e728739058a310b),(308,p 0x98e7385),(679,p 0x88e7385),(679,p 0x108405),(679,p 0x5)] [])
theorem t12477_ok : checkTreeNode 11 72 7 [0,1,0,2,6,5,0,0,3,4] [] [] t12477 = true := by
  decide +kernel
def t12476 : CertTree := (.conflictDup 1 3 8 10)
theorem t12476_ok : checkTreeNode 11 72 7 [0,1,6,2,0,5,0,0,3,4] [] [] t12476 = true := by
  decide +kernel
def t12475 : CertTree := (.conflictDup 0 2 8 10)
theorem t12475_ok : checkTreeNode 11 72 7 [6,1,0,2,0,5,0,0,3,4] [] [] t12475 = true := by
  decide +kernel
def t12474 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12474_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,0,0,3,4] [6] [] t12474 = true := by
  decide +kernel
def t12473 : CertTree := (.advance 8 10 t30307)
theorem t12473_ok : checkTreeNode 11 72 7 [5,1,0,2,0,0,0,0,3,4] [] [] t12473 = true := by
  dsimp only [t12473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30307_ok]
  decide +kernel
def t3918 : CertTree := (.dual 10003 [(526,p 0xaaa88e628731068c310b),(527,p 0xaaa88e628731058a3109),(1579,p 0x2278c6305),(1052,p 0x108405)] [])
theorem t3918_ok : checkTreeNode 11 72 6 [0,1,0,2,4,0,0,0,5,3] [] [] t3918 = true := by
  decide +kernel
def t3917 : CertTree := (.dual 10002 [(426,p 0x1529282a990628831068c310b),(212,p 0x1529282a990628831058a310b),(426,p 0x1529282a88e628631058a3109),(213,p 0x1525280c6305),(2340,p 0x129485)] [])
theorem t3917_ok : checkTreeNode 11 72 6 [0,1,0,2,4,0,0,5,0,3] [] [] t3917 = true := by
  decide +kernel
def t3916 : CertTree := (.dual 10000 [(1111,p 0x1554a41c890628831058a310b),(1111,p 0x149483),(3334,p 0x3)] [])
theorem t3916_ok : checkTreeNode 11 72 6 [0,1,0,2,4,0,5,0,0,3] [] [] t3916 = true := by
  decide +kernel
def t3915 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t3915_ok : checkTreeNode 11 72 6 [0,1,0,2,4,5,0,0,0,3] [] [] t3915 = true := by
  decide +kernel
def t3914 : CertTree := (.conflictDup 1 3 3 5)
theorem t3914_ok : checkTreeNode 11 72 6 [0,1,5,2,4,0,0,0,0,3] [] [] t3914 = true := by
  decide +kernel
def t3913 : CertTree := (.conflictDup 0 2 3 5)
theorem t3913_ok : checkTreeNode 11 72 6 [5,1,0,2,4,0,0,0,0,3] [] [] t3913 = true := by
  decide +kernel
def t3912 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731068a310b),(2,p 0x2aaaa88e62863105883109),(2,p 0x1554f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t3912_ok : checkTreeNode 11 72 6 [0,1,0,2,4,0,0,0,0,3] [5] [] t3912 = true := by
  decide +kernel
def t3910 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t3910_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,0,5,3,4] [] [] t3910 = true := by
  decide +kernel
def t3909 : CertTree := (.branch false t12480 [(0,t12481),(2,t12482),(4,t12483),(5,t12484),(7,t12485)])
theorem t3909_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,5,0,3,4] [] [] t3909 = true := by
  dsimp only [t3909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12480_ok,t12481_ok,t12482_ok,t12483_ok,t12484_ok,t12485_ok]
  decide +kernel
def t3908 : CertTree := (.branch false t12474 [(0,t12475),(2,t12476),(4,t12477),(6,t12478),(7,t12479)])
theorem t3908_ok : checkTreeNode 11 72 6 [0,1,0,2,0,5,0,0,3,4] [] [] t3908 = true := by
  dsimp only [t3908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12474_ok,t12475_ok,t12476_ok,t12477_ok,t12478_ok,t12479_ok]
  decide +kernel
def t3907 : CertTree := (.conflictDup 3 5 8 10)
theorem t3907_ok : checkTreeNode 11 72 6 [0,1,0,2,5,0,0,0,3,4] [] [] t3907 = true := by
  decide +kernel
def t3906 : CertTree := (.conflictDup 2 4 8 10)
theorem t3906_ok : checkTreeNode 11 72 6 [0,1,5,2,0,0,0,0,3,4] [] [] t3906 = true := by
  decide +kernel
def t3905 : CertTree := (.advance 0 2 t12473)
theorem t3905_ok : checkTreeNode 11 72 6 [5,1,0,2,0,0,0,0,3,4] [] [] t3905 = true := by
  dsimp only [t3905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12473_ok]
  decide +kernel
def t3904 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t3904_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,0,0,3,4] [5] [] t3904 = true := by
  decide +kernel
def t892 : CertTree := (.branch false t3912 [(0,t3913),(2,t3914),(5,t3915),(6,t3916),(7,t3917),(8,t3918)])
theorem t892_ok : checkTreeNode 11 72 5 [0,1,0,2,4,0,0,0,0,3] [] [] t892 = true := by
  dsimp only [t892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3912_ok,t3913_ok,t3914_ok,t3915_ok,t3916_ok,t3917_ok,t3918_ok]
  decide +kernel
def t891 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a30a510b),(2,p 0x1555544f18a40a5189),(2,p 0xaaa79e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t891_ok : checkTreeNode 11 72 5 [0,1,4,2,0,0,0,0,0,3] [] [] t891 = true := by
  decide +kernel
def t889 : CertTree := (.dual 30 [(1,p 0x55555544729068a310b),(2,p 0x5555513c62905883109),(2,p 0x5553cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t889_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,0,0,3] [4] [] t889 = true := by
  decide +kernel
def t888 : CertTree := (.branch false t3904 [(0,t3905),(2,t3906),(4,t3907),(5,t3908),(6,t3909),(7,t3910)])
theorem t888_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,0,3,4] [] [] t888 = true := by
  dsimp only [t888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3904_ok,t3905_ok,t3906_ok,t3907_ok,t3908_ok,t3909_ok,t3910_ok]
  decide +kernel
def t887 : CertTree := (.dual 10002 [(1667,p 0x54a52452904d13462904883109),(833,p 0xa94a48a52089a58a5205),(833,p 0x1529491a58a5205)] [])
theorem t887_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,4,3,0] [] [] t887 = true := by
  decide +kernel
end Pure11L72
