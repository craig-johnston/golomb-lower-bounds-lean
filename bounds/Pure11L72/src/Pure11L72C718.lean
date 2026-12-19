import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228955 : CertTree := (.conflictDup 0 3 6 10)
theorem t228955_ok : checkTreeNode 11 72 17 [1,16,8,6,4,11,13,7,2,3] [] [] t228955 = true := by
  decide +kernel
def t228954 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t228954_ok : checkTreeNode 11 72 17 [1,0,8,6,4,11,13,7,2,3] [16] [] t228954 = true := by
  decide +kernel
def t228953 : CertTree := (.conflictDup 1 3 6 8)
theorem t228953_ok : checkTreeNode 11 72 17 [1,7,16,6,4,9,11,12,2,3] [15] [] t228953 = true := by
  decide +kernel
def t228952 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228952_ok : checkTreeNode 11 72 17 [1,7,0,6,4,9,11,12,2,3] [16,15] [] t228952 = true := by
  decide +kernel
def t226681 : CertTree := (.branch false t228954 [(1,t228955)])
theorem t226681_ok : checkTreeNode 11 72 16 [1,0,8,6,4,11,13,7,2,3] [] [] t226681 = true := by
  dsimp only [t226681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228954_ok,t228955_ok]
  decide +kernel
def t226680 : CertTree := (.conflictDup 1 4 6 10)
theorem t226680_ok : checkTreeNode 11 72 16 [1,7,15,6,4,9,11,12,2,3] [] [] t226680 = true := by
  decide +kernel
def t226679 : CertTree := (.branch false t228952 [(2,t228953)])
theorem t226679_ok : checkTreeNode 11 72 16 [1,7,0,6,4,9,11,12,2,3] [15] [] t226679 = true := by
  dsimp only [t226679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228952_ok,t228953_ok]
  decide +kernel
def t222258 : CertTree := (.advance 4 6 t226681)
theorem t222258_ok : checkTreeNode 11 72 15 [1,0,8,6,4,11,13,7,2,3] [] [] t222258 = true := by
  dsimp only [t222258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226681_ok]
  decide +kernel
def t222257 : CertTree := (.conflictDup 4 6 6 8)
theorem t222257_ok : checkTreeNode 11 72 15 [1,8,0,6,4,14,7,11,2,3] [12] [] t222257 = true := by
  decide +kernel
def t222256 : CertTree := (.conflictDup 0 3 6 10)
theorem t222256_ok : checkTreeNode 11 72 15 [1,8,14,6,4,0,7,11,2,3] [12] [] t222256 = true := by
  decide +kernel
def t222255 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t222255_ok : checkTreeNode 11 72 15 [1,8,0,6,4,0,7,11,2,3] [14,12] [] t222255 = true := by
  decide +kernel
def t222254 : CertTree := (.conflictDup 1 5 5 8)
theorem t222254_ok : checkTreeNode 11 72 15 [1,8,14,6,4,7,12,13,2,3] [] [] t222254 = true := by
  decide +kernel
def t222253 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222253_ok : checkTreeNode 11 72 15 [1,8,0,6,4,7,12,13,2,3] [14] [] t222253 = true := by
  decide +kernel
def t222252 : CertTree := (.branch false t226679 [(2,t226680)])
theorem t222252_ok : checkTreeNode 11 72 15 [1,7,0,6,4,9,11,12,2,3] [] [] t222252 = true := by
  dsimp only [t222252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226679_ok,t226680_ok]
  decide +kernel
def t211973 : CertTree := (.advance 2 4 t222258)
theorem t211973_ok : checkTreeNode 11 72 14 [1,0,8,6,4,11,13,7,2,3] [] [] t211973 = true := by
  dsimp only [t211973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222258_ok]
  decide +kernel
def t211972 : CertTree := (.conflictDup 1 3 3 6)
theorem t211972_ok : checkTreeNode 11 72 14 [1,13,8,6,4,11,0,7,2,3] [] [] t211972 = true := by
  decide +kernel
def t211971 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211971_ok : checkTreeNode 11 72 14 [1,0,8,6,4,11,0,7,2,3] [13] [] t211971 = true := by
  decide +kernel
def t211970 : CertTree := (.branch false t222255 [(2,t222256),(5,t222257)])
theorem t211970_ok : checkTreeNode 11 72 14 [1,8,0,6,4,0,7,11,2,3] [12] [] t211970 = true := by
  dsimp only [t211970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222255_ok,t222256_ok,t222257_ok]
  decide +kernel
def t211969 : CertTree := (.conflictDup 5 7 7 10)
theorem t211969_ok : checkTreeNode 11 72 14 [1,8,0,6,4,11,7,13,2,3] [12] [] t211969 = true := by
  decide +kernel
def t211968 : CertTree := (.conflictDup 0 3 4 7)
theorem t211968_ok : checkTreeNode 11 72 14 [1,8,13,6,4,11,7,0,2,3] [12] [] t211968 = true := by
  decide +kernel
def t211967 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211967_ok : checkTreeNode 11 72 14 [1,8,0,6,4,11,7,0,2,3] [13,12] [] t211967 = true := by
  decide +kernel
def t211966 : CertTree := (.conflictDup 4 6 7 10)
theorem t211966_ok : checkTreeNode 11 72 14 [1,8,0,6,4,13,7,12,2,3] [11] [] t211966 = true := by
  decide +kernel
def t211965 : CertTree := (.conflictDup 1 3 6 9)
theorem t211965_ok : checkTreeNode 11 72 14 [1,8,13,6,4,0,7,12,2,3] [11] [] t211965 = true := by
  decide +kernel
def t211964 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211964_ok : checkTreeNode 11 72 14 [1,8,0,6,4,0,7,12,2,3] [13,11] [] t211964 = true := by
  decide +kernel
def t211963 : CertTree := (.conflictDup 3 6 6 9)
theorem t211963_ok : checkTreeNode 11 72 14 [1,8,0,6,4,12,7,13,2,3] [11] [] t211963 = true := by
  decide +kernel
def t211962 : CertTree := (.conflictDup 2 4 5 7)
theorem t211962_ok : checkTreeNode 11 72 14 [1,8,13,6,4,12,7,0,2,3] [11] [] t211962 = true := by
  decide +kernel
def t211961 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211961_ok : checkTreeNode 11 72 14 [1,8,0,6,4,12,7,0,2,3] [13,11] [] t211961 = true := by
  decide +kernel
def t211960 : CertTree := (.branch false t222253 [(2,t222254)])
theorem t211960_ok : checkTreeNode 11 72 14 [1,8,0,6,4,7,12,13,2,3] [] [] t211960 = true := by
  dsimp only [t211960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222253_ok,t222254_ok]
  decide +kernel
def t211959 : CertTree := (.conflictDup 2 4 5 7)
theorem t211959_ok : checkTreeNode 11 72 14 [1,8,13,6,4,7,12,0,2,3] [] [] t211959 = true := by
  decide +kernel
def t211958 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t211958_ok : checkTreeNode 11 72 14 [1,8,0,6,4,7,12,0,2,3] [13] [] t211958 = true := by
  decide +kernel
def t211957 : CertTree := (.conflictDup 2 4 7 10)
theorem t211957_ok : checkTreeNode 11 72 14 [1,8,12,6,4,7,0,13,2,3] [] [] t211957 = true := by
  decide +kernel
def t211956 : CertTree := (.conflictDup 1 3 5 7)
theorem t211956_ok : checkTreeNode 11 72 14 [1,8,12,6,4,7,13,0,2,3] [] [] t211956 = true := by
  decide +kernel
def t211955 : CertTree := (.dual 2 [(1,p 0x2639ce)] [])
theorem t211955_ok : checkTreeNode 11 72 14 [1,8,12,6,4,7,0,0,2,3] [13] [] t211955 = true := by
  decide +kernel
def t211954 : CertTree := (.conflictDup 4 6 7 9)
theorem t211954_ok : checkTreeNode 11 72 14 [1,7,0,6,4,11,9,13,2,3] [12] [] t211954 = true := by
  decide +kernel
def t211953 : CertTree := (.conflictDup 1 3 5 7)
theorem t211953_ok : checkTreeNode 11 72 14 [1,7,13,6,4,11,9,0,2,3] [12] [] t211953 = true := by
  decide +kernel
def t211952 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211952_ok : checkTreeNode 11 72 14 [1,7,0,6,4,11,9,0,2,3] [13,12] [] t211952 = true := by
  decide +kernel
def t211951 : CertTree := (.conflictDup 3 6 6 8)
theorem t211951_ok : checkTreeNode 11 72 14 [1,7,0,6,4,12,9,13,2,3] [11] [] t211951 = true := by
  decide +kernel
def t211950 : CertTree := (.conflictDup 0 3 5 7)
theorem t211950_ok : checkTreeNode 11 72 14 [1,7,13,6,4,12,9,0,2,3] [11] [] t211950 = true := by
  decide +kernel
def t211949 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211949_ok : checkTreeNode 11 72 14 [1,7,0,6,4,12,9,0,2,3] [13,11] [] t211949 = true := by
  decide +kernel
def t211948 : CertTree := (.advance 7 9 t222252)
theorem t211948_ok : checkTreeNode 11 72 14 [1,7,0,6,4,9,11,12,2,3] [] [] t211948 = true := by
  dsimp only [t211948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222252_ok]
  decide +kernel
def t211947 : CertTree := (.conflictDup 2 4 7 10)
theorem t211947_ok : checkTreeNode 11 72 14 [1,8,6,12,4,7,10,13,2,3] [] [] t211947 = true := by
  decide +kernel
def t211946 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t211946_ok : checkTreeNode 11 72 14 [1,8,6,12,4,7,10,0,2,3] [13] [] t211946 = true := by
  decide +kernel
def t191615 : CertTree := (.branch false t211971 [(1,t211972),(6,t211973)])
theorem t191615_ok : checkTreeNode 11 72 13 [1,0,8,6,4,11,0,7,2,3] [] [] t191615 = true := by
  dsimp only [t191615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211971_ok,t211972_ok,t211973_ok]
  decide +kernel
def t191614 : CertTree := (.conflictDup 4 6 7 10)
theorem t191614_ok : checkTreeNode 11 72 13 [1,8,0,6,4,12,7,11,2,3] [] [] t191614 = true := by
  decide +kernel
def t191613 : CertTree := (.conflictDup 1 3 6 9)
theorem t191613_ok : checkTreeNode 11 72 13 [1,8,12,6,4,0,7,11,2,3] [] [] t191613 = true := by
  decide +kernel
def t191612 : CertTree := (.advance 7 9 t211970)
theorem t191612_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,7,11,2,3] [12] [] t191612 = true := by
  dsimp only [t191612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211970_ok]
  decide +kernel
def t191611 : CertTree := (.conflictDup 3 6 6 9)
theorem t191611_ok : checkTreeNode 11 72 13 [1,8,0,6,4,11,7,12,2,3] [] [] t191611 = true := by
  decide +kernel
def t191610 : CertTree := (.conflictDup 2 4 5 7)
theorem t191610_ok : checkTreeNode 11 72 13 [1,8,12,6,4,11,7,0,2,3] [] [] t191610 = true := by
  decide +kernel
def t191609 : CertTree := (.branch false t211967 [(2,t211968),(7,t211969)])
theorem t191609_ok : checkTreeNode 11 72 13 [1,8,0,6,4,11,7,0,2,3] [12] [] t191609 = true := by
  dsimp only [t191609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211967_ok,t211968_ok,t211969_ok]
  decide +kernel
def t191608 : CertTree := (.conflictDup 2 4 7 10)
theorem t191608_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,7,12,2,3] [] [] t191608 = true := by
  decide +kernel
def t191607 : CertTree := (.conflictDup 1 3 5 7)
theorem t191607_ok : checkTreeNode 11 72 13 [1,8,11,6,4,12,7,0,2,3] [] [] t191607 = true := by
  decide +kernel
def t191606 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t191606_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,7,0,2,3] [12] [] t191606 = true := by
  decide +kernel
def t191605 : CertTree := (.branch false t211964 [(2,t211965),(5,t211966)])
theorem t191605_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,7,12,2,3] [11] [] t191605 = true := by
  dsimp only [t191605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211964_ok,t211965_ok,t211966_ok]
  decide +kernel
def t191604 : CertTree := (.branch false t211961 [(2,t211962),(7,t211963)])
theorem t191604_ok : checkTreeNode 11 72 13 [1,8,0,6,4,12,7,0,2,3] [11] [] t191604 = true := by
  dsimp only [t191604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211961_ok,t211962_ok,t211963_ok]
  decide +kernel
def t191603 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t191603_ok : checkTreeNode 11 72 13 [1,8,12,6,4,0,7,0,2,3] [11] [] t191603 = true := by
  decide +kernel
def t191602 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t191602_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,7,0,2,3] [12,11] [] t191602 = true := by
  decide +kernel
def t191601 : CertTree := (.conflictDup 3 6 7 10)
theorem t191601_ok : checkTreeNode 11 72 13 [1,0,8,6,4,7,9,12,2,3] [] [] t191601 = true := by
  decide +kernel
def t191600 : CertTree := (.conflictDup 1 3 4 7)
theorem t191600_ok : checkTreeNode 11 72 13 [1,12,8,6,4,7,9,0,2,3] [] [] t191600 = true := by
  decide +kernel
def t191599 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t191599_ok : checkTreeNode 11 72 13 [1,0,8,6,4,7,9,0,2,3] [12] [] t191599 = true := by
  decide +kernel
def t191598 : CertTree := (.conflictDup 3 6 7 10)
theorem t191598_ok : checkTreeNode 11 72 13 [1,8,0,6,4,7,0,12,2,3] [] [] t191598 = true := by
  decide +kernel
def t191597 : CertTree := (.branch false t211958 [(2,t211959),(7,t211960)])
theorem t191597_ok : checkTreeNode 11 72 13 [1,8,0,6,4,7,12,0,2,3] [] [] t191597 = true := by
  dsimp only [t191597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211958_ok,t211959_ok,t211960_ok]
  decide +kernel
def t191596 : CertTree := (.branch false t211955 [(6,t211956),(7,t211957)])
theorem t191596_ok : checkTreeNode 11 72 13 [1,8,12,6,4,7,0,0,2,3] [] [] t191596 = true := by
  dsimp only [t191596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211955_ok,t211956_ok,t211957_ok]
  decide +kernel
def t191595 : CertTree := (.dual 2 [(1,p 0x4c739c18c6)] [])
theorem t191595_ok : checkTreeNode 11 72 13 [1,8,0,6,4,7,0,0,2,3] [12] [] t191595 = true := by
  decide +kernel
def t191594 : CertTree := (.conflictDup 2 5 7 10)
theorem t191594_ok : checkTreeNode 11 72 13 [1,8,7,6,4,0,11,12,2,3] [] [] t191594 = true := by
  decide +kernel
def t191593 : CertTree := (.conflictDup 0 3 4 6)
theorem t191593_ok : checkTreeNode 11 72 13 [1,8,7,6,4,12,11,0,2,3] [] [] t191593 = true := by
  decide +kernel
def t191592 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191592_ok : checkTreeNode 11 72 13 [1,8,7,6,4,0,11,0,2,3] [12] [] t191592 = true := by
  decide +kernel
def t191591 : CertTree := (.conflictDup 4 6 7 10)
theorem t191591_ok : checkTreeNode 11 72 13 [1,7,0,6,4,12,9,11,2,3] [] [] t191591 = true := by
  decide +kernel
def t191590 : CertTree := (.conflictDup 1 4 6 10)
theorem t191590_ok : checkTreeNode 11 72 13 [1,7,12,6,4,0,9,11,2,3] [] [] t191590 = true := by
  decide +kernel
def t191589 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t191589_ok : checkTreeNode 11 72 13 [1,7,0,6,4,0,9,11,2,3] [12] [] t191589 = true := by
  decide +kernel
def t191588 : CertTree := (.conflictDup 3 6 6 8)
theorem t191588_ok : checkTreeNode 11 72 13 [1,7,0,6,4,11,9,12,2,3] [] [] t191588 = true := by
  decide +kernel
def t191587 : CertTree := (.conflictDup 0 3 5 7)
theorem t191587_ok : checkTreeNode 11 72 13 [1,7,12,6,4,11,9,0,2,3] [] [] t191587 = true := by
  decide +kernel
def t191586 : CertTree := (.branch false t211952 [(2,t211953),(7,t211954)])
theorem t191586_ok : checkTreeNode 11 72 13 [1,7,0,6,4,11,9,0,2,3] [12] [] t191586 = true := by
  dsimp only [t191586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211952_ok,t211953_ok,t211954_ok]
  decide +kernel
def t191585 : CertTree := (.conflictDup 2 4 7 10)
theorem t191585_ok : checkTreeNode 11 72 13 [1,7,11,6,4,0,9,12,2,3] [] [] t191585 = true := by
  decide +kernel
def t191584 : CertTree := (.conflictDup 2 5 5 7)
theorem t191584_ok : checkTreeNode 11 72 13 [1,7,11,6,4,12,9,0,2,3] [] [] t191584 = true := by
  decide +kernel
def t191583 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t191583_ok : checkTreeNode 11 72 13 [1,7,11,6,4,0,9,0,2,3] [12] [] t191583 = true := by
  decide +kernel
def t191582 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t191582_ok : checkTreeNode 11 72 13 [1,7,0,6,4,0,9,12,2,3] [11] [] t191582 = true := by
  decide +kernel
def t191581 : CertTree := (.branch false t211949 [(2,t211950),(7,t211951)])
theorem t191581_ok : checkTreeNode 11 72 13 [1,7,0,6,4,12,9,0,2,3] [11] [] t191581 = true := by
  dsimp only [t191581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211949_ok,t211950_ok,t211951_ok]
  decide +kernel
def t191580 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t191580_ok : checkTreeNode 11 72 13 [1,7,12,6,4,0,9,0,2,3] [11] [] t191580 = true := by
  decide +kernel
def t191579 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t191579_ok : checkTreeNode 11 72 13 [1,7,0,6,4,0,9,0,2,3] [12,11] [] t191579 = true := by
  decide +kernel
def t191578 : CertTree := (.advance 4 6 t211948)
theorem t191578_ok : checkTreeNode 11 72 13 [1,7,0,6,4,9,11,12,2,3] [] [] t191578 = true := by
  dsimp only [t191578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211948_ok]
  decide +kernel
def t191577 : CertTree := (.conflictDup 0 3 5 7)
theorem t191577_ok : checkTreeNode 11 72 13 [1,7,12,6,4,9,11,0,2,3] [] [] t191577 = true := by
  decide +kernel
def t191576 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t191576_ok : checkTreeNode 11 72 13 [1,7,0,6,4,9,11,0,2,3] [12] [] t191576 = true := by
  decide +kernel
def t191575 : CertTree := (.conflictDup 0 3 7 10)
theorem t191575_ok : checkTreeNode 11 72 13 [1,7,9,6,4,0,11,12,2,3] [] [] t191575 = true := by
  decide +kernel
def t191574 : CertTree := (.conflictDup 0 4 5 7)
theorem t191574_ok : checkTreeNode 11 72 13 [1,7,9,6,4,12,11,0,2,3] [] [] t191574 = true := by
  decide +kernel
def t191573 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191573_ok : checkTreeNode 11 72 13 [1,7,9,6,4,0,11,0,2,3] [12] [] t191573 = true := by
  decide +kernel
def t191572 : CertTree := (.conflictDup 2 5 6 10)
theorem t191572_ok : checkTreeNode 11 72 13 [1,0,6,12,4,7,9,8,2,3] [] [] t191572 = true := by
  decide +kernel
def t191571 : CertTree := (.conflictDup 0 2 7 10)
theorem t191571_ok : checkTreeNode 11 72 13 [1,12,6,0,4,7,9,8,2,3] [] [] t191571 = true := by
  decide +kernel
def t191570 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t191570_ok : checkTreeNode 11 72 13 [1,0,6,0,4,7,9,8,2,3] [12] [] t191570 = true := by
  decide +kernel
def t191569 : CertTree := (.conflictDup 5 7 7 10)
theorem t191569_ok : checkTreeNode 11 72 13 [1,8,6,0,4,7,10,12,2,3] [] [] t191569 = true := by
  decide +kernel
def t191568 : CertTree := (.branch false t211946 [(7,t211947)])
theorem t191568_ok : checkTreeNode 11 72 13 [1,8,6,12,4,7,10,0,2,3] [] [] t191568 = true := by
  dsimp only [t191568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211946_ok,t211947_ok]
  decide +kernel
def t191567 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t191567_ok : checkTreeNode 11 72 13 [1,8,6,0,4,7,10,0,2,3] [12] [] t191567 = true := by
  decide +kernel
def t191566 : CertTree := (.conflictDup 2 5 7 10)
theorem t191566_ok : checkTreeNode 11 72 13 [1,9,6,7,4,0,8,12,2,3] [] [] t191566 = true := by
  decide +kernel
def t191565 : CertTree := (.conflictDup 0 3 4 6)
theorem t191565_ok : checkTreeNode 11 72 13 [1,9,6,7,4,12,8,0,2,3] [] [] t191565 = true := by
  decide +kernel
def t191564 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191564_ok : checkTreeNode 11 72 13 [1,9,6,7,4,0,8,0,2,3] [12] [] t191564 = true := by
  decide +kernel
def t191563 : CertTree := (.conflictDup 2 5 7 10)
theorem t191563_ok : checkTreeNode 11 72 13 [1,8,6,7,4,0,10,12,2,3] [] [] t191563 = true := by
  decide +kernel
def t191562 : CertTree := (.conflictDup 0 4 5 7)
theorem t191562_ok : checkTreeNode 11 72 13 [1,8,6,7,4,12,10,0,2,3] [] [] t191562 = true := by
  decide +kernel
def t191561 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191561_ok : checkTreeNode 11 72 13 [1,8,6,7,4,0,10,0,2,3] [12] [] t191561 = true := by
  decide +kernel
def t162204 : CertTree := (.conflictDup 4 6 6 8)
theorem t162204_ok : checkTreeNode 11 72 12 [1,0,0,6,4,11,8,7,2,3] [] [] t162204 = true := by
  decide +kernel
def t162203 : CertTree := (.conflictDup 2 4 6 9)
theorem t162203_ok : checkTreeNode 11 72 12 [1,0,11,6,4,0,8,7,2,3] [] [] t162203 = true := by
  decide +kernel
def t162202 : CertTree := (.conflictDup 0 2 7 10)
theorem t162202_ok : checkTreeNode 11 72 12 [1,11,0,6,4,0,8,7,2,3] [] [] t162202 = true := by
  decide +kernel
def t162201 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t162201_ok : checkTreeNode 11 72 12 [1,0,0,6,4,0,8,7,2,3] [11] [] t162201 = true := by
  decide +kernel
def t162200 : CertTree := (.conflictDup 2 5 6 8)
theorem t162200_ok : checkTreeNode 11 72 12 [1,0,8,6,4,0,11,7,2,3] [] [] t162200 = true := by
  decide +kernel
def t162199 : CertTree := (.advance 7 10 t191615)
theorem t162199_ok : checkTreeNode 11 72 12 [1,0,8,6,4,11,0,7,2,3] [] [] t162199 = true := by
  dsimp only [t162199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191615_ok]
  decide +kernel
def t162198 : CertTree := (.conflictDup 0 2 7 10)
theorem t162198_ok : checkTreeNode 11 72 12 [1,11,8,6,4,0,0,7,2,3] [] [] t162198 = true := by
  decide +kernel
def t162197 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t162197_ok : checkTreeNode 11 72 12 [1,0,8,6,4,0,0,7,2,3] [11] [] t162197 = true := by
  decide +kernel
def t162196 : CertTree := (.conflictDup 5 7 7 10)
theorem t162196_ok : checkTreeNode 11 72 12 [1,0,8,6,4,9,7,11,2,3] [] [] t162196 = true := by
  decide +kernel
def t162195 : CertTree := (.conflictDup 0 3 4 7)
theorem t162195_ok : checkTreeNode 11 72 12 [1,11,8,6,4,9,7,0,2,3] [] [] t162195 = true := by
  decide +kernel
def t162194 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162194_ok : checkTreeNode 11 72 12 [1,0,8,6,4,9,7,0,2,3] [11] [] t162194 = true := by
  decide +kernel
def t162193 : CertTree := (.branch false t191612 [(2,t191613),(5,t191614)])
theorem t162193_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,7,11,2,3] [] [] t162193 = true := by
  dsimp only [t162193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191612_ok,t191613_ok,t191614_ok]
  decide +kernel
def t162192 : CertTree := (.branch false t191609 [(2,t191610),(7,t191611)])
theorem t162192_ok : checkTreeNode 11 72 12 [1,8,0,6,4,11,7,0,2,3] [] [] t162192 = true := by
  dsimp only [t162192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191609_ok,t191610_ok,t191611_ok]
  decide +kernel
def t162191 : CertTree := (.branch false t191606 [(5,t191607),(7,t191608)])
theorem t162191_ok : checkTreeNode 11 72 12 [1,8,11,6,4,0,7,0,2,3] [] [] t162191 = true := by
  dsimp only [t162191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191606_ok,t191607_ok,t191608_ok]
  decide +kernel
def t162190 : CertTree := (.branch false t191602 [(2,t191603),(5,t191604),(7,t191605)])
theorem t162190_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,7,0,2,3] [11] [] t162190 = true := by
  dsimp only [t162190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191602_ok,t191603_ok,t191604_ok,t191605_ok]
  decide +kernel
def t162189 : CertTree := (.branch false t191599 [(1,t191600),(7,t191601)])
theorem t162189_ok : checkTreeNode 11 72 12 [1,0,8,6,4,7,9,0,2,3] [] [] t162189 = true := by
  dsimp only [t162189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191599_ok,t191600_ok,t191601_ok]
  decide +kernel
def t162188 : CertTree := (.branch false t191595 [(2,t191596),(6,t191597),(7,t191598)])
theorem t162188_ok : checkTreeNode 11 72 12 [1,8,0,6,4,7,0,0,2,3] [] [] t162188 = true := by
  dsimp only [t162188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191595_ok,t191596_ok,t191597_ok,t191598_ok]
  decide +kernel
def t162187 : CertTree := (.conflictDup 0 3 7 10)
theorem t162187_ok : checkTreeNode 11 72 12 [1,8,7,6,4,0,0,11,2,3] [] [] t162187 = true := by
  decide +kernel
def t162186 : CertTree := (.branch false t191592 [(5,t191593),(7,t191594)])
theorem t162186_ok : checkTreeNode 11 72 12 [1,8,7,6,4,0,11,0,2,3] [] [] t162186 = true := by
  dsimp only [t162186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191592_ok,t191593_ok,t191594_ok]
  decide +kernel
def t162185 : CertTree := (.conflictDup 1 3 4 6)
theorem t162185_ok : checkTreeNode 11 72 12 [1,8,7,6,4,11,0,0,2,3] [] [] t162185 = true := by
  decide +kernel
def t162184 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t162184_ok : checkTreeNode 11 72 12 [1,8,7,6,4,0,0,0,2,3] [11] [] t162184 = true := by
  decide +kernel
def t162183 : CertTree := (.branch false t191589 [(2,t191590),(5,t191591)])
theorem t162183_ok : checkTreeNode 11 72 12 [1,7,0,6,4,0,9,11,2,3] [] [] t162183 = true := by
  dsimp only [t162183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191589_ok,t191590_ok,t191591_ok]
  decide +kernel
def t162182 : CertTree := (.branch false t191586 [(2,t191587),(7,t191588)])
theorem t162182_ok : checkTreeNode 11 72 12 [1,7,0,6,4,11,9,0,2,3] [] [] t162182 = true := by
  dsimp only [t162182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191586_ok,t191587_ok,t191588_ok]
  decide +kernel
def t162181 : CertTree := (.branch false t191583 [(5,t191584),(7,t191585)])
theorem t162181_ok : checkTreeNode 11 72 12 [1,7,11,6,4,0,9,0,2,3] [] [] t162181 = true := by
  dsimp only [t162181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191583_ok,t191584_ok,t191585_ok]
  decide +kernel
def t162180 : CertTree := (.branch false t191579 [(2,t191580),(5,t191581),(7,t191582)])
theorem t162180_ok : checkTreeNode 11 72 12 [1,7,0,6,4,0,9,0,2,3] [11] [] t162180 = true := by
  dsimp only [t162180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191579_ok,t191580_ok,t191581_ok,t191582_ok]
  decide +kernel
def t162179 : CertTree := (.conflictDup 4 6 7 9)
theorem t162179_ok : checkTreeNode 11 72 12 [1,7,0,6,4,9,0,11,2,3] [] [] t162179 = true := by
  decide +kernel
def t162178 : CertTree := (.branch false t191576 [(2,t191577),(7,t191578)])
theorem t162178_ok : checkTreeNode 11 72 12 [1,7,0,6,4,9,11,0,2,3] [] [] t162178 = true := by
  dsimp only [t162178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191576_ok,t191577_ok,t191578_ok]
  decide +kernel
def t162177 : CertTree := (.conflictDup 0 3 3 6)
theorem t162177_ok : checkTreeNode 11 72 12 [1,7,11,6,4,9,0,0,2,3] [] [] t162177 = true := by
  decide +kernel
def t162176 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t162176_ok : checkTreeNode 11 72 12 [1,7,0,6,4,9,0,0,2,3] [11] [] t162176 = true := by
  decide +kernel
def t162175 : CertTree := (.conflictDup 1 3 7 10)
theorem t162175_ok : checkTreeNode 11 72 12 [1,7,9,6,4,0,0,11,2,3] [] [] t162175 = true := by
  decide +kernel
def t162174 : CertTree := (.branch false t191573 [(5,t191574),(7,t191575)])
theorem t162174_ok : checkTreeNode 11 72 12 [1,7,9,6,4,0,11,0,2,3] [] [] t162174 = true := by
  dsimp only [t162174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191573_ok,t191574_ok,t191575_ok]
  decide +kernel
def t162173 : CertTree := (.conflictDup 2 4 4 6)
theorem t162173_ok : checkTreeNode 11 72 12 [1,7,9,6,4,11,0,0,2,3] [] [] t162173 = true := by
  decide +kernel
def t162172 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t162172_ok : checkTreeNode 11 72 12 [1,7,9,6,4,0,0,0,2,3] [11] [] t162172 = true := by
  decide +kernel
def t162171 : CertTree := (.conflictDup 2 4 6 9)
theorem t162171_ok : checkTreeNode 11 72 12 [1,0,6,11,4,10,8,7,2,3] [] [] t162171 = true := by
  decide +kernel
def t162170 : CertTree := (.conflictDup 0 2 7 10)
theorem t162170_ok : checkTreeNode 11 72 12 [1,11,6,0,4,10,8,7,2,3] [] [] t162170 = true := by
  decide +kernel
def t162169 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t162169_ok : checkTreeNode 11 72 12 [1,0,6,0,4,10,8,7,2,3] [11] [] t162169 = true := by
  decide +kernel
def t162168 : CertTree := (.conflictDup 0 3 7 10)
theorem t162168_ok : checkTreeNode 11 72 12 [1,9,6,8,4,0,7,11,2,3] [] [] t162168 = true := by
  decide +kernel
def t162167 : CertTree := (.conflictDup 2 5 5 7)
theorem t162167_ok : checkTreeNode 11 72 12 [1,9,6,8,4,11,7,0,2,3] [] [] t162167 = true := by
  decide +kernel
def t162166 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t162166_ok : checkTreeNode 11 72 12 [1,9,6,8,4,0,7,0,2,3] [11] [] t162166 = true := by
  decide +kernel
def t162165 : CertTree := (.dual 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] [])
theorem t162165_ok : checkTreeNode 11 72 12 [1,8,6,0,4,0,7,11,2,3] [10] [] t162165 = true := by
  decide +kernel
def t162164 : CertTree := (.conflictDup 0 3 4 6)
theorem t162164_ok : checkTreeNode 11 72 12 [1,8,6,0,4,11,7,0,2,3] [10] [] t162164 = true := by
  decide +kernel
def t162163 : CertTree := (.conflictDup 0 3 3 5)
theorem t162163_ok : checkTreeNode 11 72 12 [1,8,6,11,4,0,7,0,2,3] [10] [] t162163 = true := by
  decide +kernel
def t162162 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t162162_ok : checkTreeNode 11 72 12 [1,8,6,0,4,0,7,0,2,3] [11,10] [] t162162 = true := by
  decide +kernel
def t162161 : CertTree := (.branch false t191570 [(1,t191571),(3,t191572)])
theorem t162161_ok : checkTreeNode 11 72 12 [1,0,6,0,4,7,9,8,2,3] [] [] t162161 = true := by
  dsimp only [t162161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191570_ok,t191571_ok,t191572_ok]
  decide +kernel
def t162160 : CertTree := (.branch false t191567 [(3,t191568),(7,t191569)])
theorem t162160_ok : checkTreeNode 11 72 12 [1,8,6,0,4,7,10,0,2,3] [] [] t162160 = true := by
  dsimp only [t162160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191567_ok,t191568_ok,t191569_ok]
  decide +kernel
def t162159 : CertTree := (.branch false t191564 [(5,t191565),(7,t191566)])
theorem t162159_ok : checkTreeNode 11 72 12 [1,9,6,7,4,0,8,0,2,3] [] [] t162159 = true := by
  dsimp only [t162159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191564_ok,t191565_ok,t191566_ok]
  decide +kernel
def t162158 : CertTree := (.branch false t191561 [(5,t191562),(7,t191563)])
theorem t162158_ok : checkTreeNode 11 72 12 [1,8,6,7,4,0,10,0,2,3] [] [] t162158 = true := by
  dsimp only [t162158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191561_ok,t191562_ok,t191563_ok]
  decide +kernel
def t162157 : CertTree := (.conflictDup 4 6 7 10)
theorem t162157_ok : checkTreeNode 11 72 12 [1,7,6,0,4,11,9,10,2,3] [] [] t162157 = true := by
  decide +kernel
def t162156 : CertTree := (.conflictDup 3 5 7 10)
theorem t162156_ok : checkTreeNode 11 72 12 [1,7,6,11,4,0,9,10,2,3] [] [] t162156 = true := by
  decide +kernel
def t162155 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(1,p 0x3463142908)] [])
theorem t162155_ok : checkTreeNode 11 72 12 [1,7,6,0,4,0,9,10,2,3] [11] [] t162155 = true := by
  decide +kernel
def t125841 : CertTree := (.branch false t162201 [(1,t162202),(2,t162203),(5,t162204)])
theorem t125841_ok : checkTreeNode 11 72 11 [1,0,0,6,4,0,8,7,2,3] [] [] t125841 = true := by
  dsimp only [t125841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162201_ok,t162202_ok,t162203_ok,t162204_ok]
  decide +kernel
def t125840 : CertTree := (.branch false t162197 [(1,t162198),(5,t162199),(6,t162200)])
theorem t125840_ok : checkTreeNode 11 72 11 [1,0,8,6,4,0,0,7,2,3] [] [] t125840 = true := by
  dsimp only [t125840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162197_ok,t162198_ok,t162199_ok,t162200_ok]
  decide +kernel
def t125839 : CertTree := (.branch false t162194 [(1,t162195),(7,t162196)])
theorem t125839_ok : checkTreeNode 11 72 11 [1,0,8,6,4,9,7,0,2,3] [] [] t125839 = true := by
  dsimp only [t125839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162194_ok,t162195_ok,t162196_ok]
  decide +kernel
def t125838 : CertTree := (.branch false t162190 [(2,t162191),(5,t162192),(7,t162193)])
theorem t125838_ok : checkTreeNode 11 72 11 [1,8,0,6,4,0,7,0,2,3] [] [] t125838 = true := by
  dsimp only [t125838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162190_ok,t162191_ok,t162192_ok,t162193_ok]
  decide +kernel
def t125837 : CertTree := (.advance 4 6 t162189)
theorem t125837_ok : checkTreeNode 11 72 11 [1,0,8,6,4,7,9,0,2,3] [] [] t125837 = true := by
  dsimp only [t125837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162189_ok]
  decide +kernel
def t125836 : CertTree := (.advance 4 6 t162188)
theorem t125836_ok : checkTreeNode 11 72 11 [1,8,0,6,4,7,0,0,2,3] [] [] t125836 = true := by
  dsimp only [t125836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162188_ok]
  decide +kernel
def t125835 : CertTree := (.branch false t162184 [(5,t162185),(6,t162186),(7,t162187)])
theorem t125835_ok : checkTreeNode 11 72 11 [1,8,7,6,4,0,0,0,2,3] [] [] t125835 = true := by
  dsimp only [t125835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162184_ok,t162185_ok,t162186_ok,t162187_ok]
  decide +kernel
def t125834 : CertTree := (.branch false t162180 [(2,t162181),(5,t162182),(7,t162183)])
theorem t125834_ok : checkTreeNode 11 72 11 [1,7,0,6,4,0,9,0,2,3] [] [] t125834 = true := by
  dsimp only [t125834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162180_ok,t162181_ok,t162182_ok,t162183_ok]
  decide +kernel
def t125833 : CertTree := (.branch false t162176 [(2,t162177),(6,t162178),(7,t162179)])
theorem t125833_ok : checkTreeNode 11 72 11 [1,7,0,6,4,9,0,0,2,3] [] [] t125833 = true := by
  dsimp only [t125833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162176_ok,t162177_ok,t162178_ok,t162179_ok]
  decide +kernel
def t125832 : CertTree := (.branch false t162172 [(5,t162173),(6,t162174),(7,t162175)])
theorem t125832_ok : checkTreeNode 11 72 11 [1,7,9,6,4,0,0,0,2,3] [] [] t125832 = true := by
  dsimp only [t125832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162172_ok,t162173_ok,t162174_ok,t162175_ok]
  decide +kernel
def t125831 : CertTree := (.branch false t162169 [(1,t162170),(3,t162171)])
theorem t125831_ok : checkTreeNode 11 72 11 [1,0,6,0,4,10,8,7,2,3] [] [] t125831 = true := by
  dsimp only [t125831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162169_ok,t162170_ok,t162171_ok]
  decide +kernel
def t125830 : CertTree := (.conflictDup 2 5 6 10)
theorem t125830_ok : checkTreeNode 11 72 11 [1,0,6,10,4,0,8,7,2,3] [] [] t125830 = true := by
  decide +kernel
def t125829 : CertTree := (.conflictDup 0 3 6 9)
theorem t125829_ok : checkTreeNode 11 72 11 [1,10,6,0,4,0,8,7,2,3] [] [] t125829 = true := by
  decide +kernel
def t125828 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t125828_ok : checkTreeNode 11 72 11 [1,0,6,0,4,0,8,7,2,3] [10] [] t125828 = true := by
  decide +kernel
def t125827 : CertTree := (.conflictDup 3 5 7 10)
theorem t125827_ok : checkTreeNode 11 72 11 [1,0,6,10,4,8,7,9,2,3] [] [] t125827 = true := by
  decide +kernel
def t125826 : CertTree := (.conflictDup 0 2 7 9)
theorem t125826_ok : checkTreeNode 11 72 11 [1,10,6,0,4,8,7,9,2,3] [] [] t125826 = true := by
  decide +kernel
def t125825 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125825_ok : checkTreeNode 11 72 11 [1,0,6,0,4,8,7,9,2,3] [10] [] t125825 = true := by
  decide +kernel
def t125824 : CertTree := (.conflictDup 3 5 7 9)
theorem t125824_ok : checkTreeNode 11 72 11 [1,0,6,8,4,9,7,10,2,3] [] [] t125824 = true := by
  decide +kernel
def t125823 : CertTree := (.conflictDup 1 3 5 7)
theorem t125823_ok : checkTreeNode 11 72 11 [1,10,6,8,4,9,7,0,2,3] [] [] t125823 = true := by
  decide +kernel
def t125822 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125822_ok : checkTreeNode 11 72 11 [1,0,6,8,4,9,7,0,2,3] [10] [] t125822 = true := by
  decide +kernel
def t125821 : CertTree := (.branch false t162166 [(5,t162167),(7,t162168)])
theorem t125821_ok : checkTreeNode 11 72 11 [1,9,6,8,4,0,7,0,2,3] [] [] t125821 = true := by
  dsimp only [t125821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162166_ok,t162167_ok,t162168_ok]
  decide +kernel
def t125820 : CertTree := (.conflictDup 0 3 7 10)
theorem t125820_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,7,10,2,3] [] [] t125820 = true := by
  decide +kernel
def t125819 : CertTree := (.conflictDup 1 3 4 6)
theorem t125819_ok : checkTreeNode 11 72 11 [1,8,6,0,4,10,7,0,2,3] [] [] t125819 = true := by
  decide +kernel
def t125818 : CertTree := (.conflictDup 1 3 3 5)
theorem t125818_ok : checkTreeNode 11 72 11 [1,8,6,10,4,0,7,0,2,3] [] [] t125818 = true := by
  decide +kernel
def t125817 : CertTree := (.branch false t162162 [(3,t162163),(5,t162164),(7,t162165)])
theorem t125817_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,7,0,2,3] [10] [] t125817 = true := by
  dsimp only [t125817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162162_ok,t162163_ok,t162164_ok,t162165_ok]
  decide +kernel
def t125816 : CertTree := (.advance 4 6 t162161)
theorem t125816_ok : checkTreeNode 11 72 11 [1,0,6,0,4,7,9,8,2,3] [] [] t125816 = true := by
  dsimp only [t125816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162161_ok]
  decide +kernel
def t125815 : CertTree := (.conflictDup 3 5 7 9)
theorem t125815_ok : checkTreeNode 11 72 11 [1,0,6,8,4,7,9,10,2,3] [] [] t125815 = true := by
  decide +kernel
def t125814 : CertTree := (.conflictDup 1 3 5 7)
theorem t125814_ok : checkTreeNode 11 72 11 [1,10,6,8,4,7,9,0,2,3] [] [] t125814 = true := by
  decide +kernel
def t125813 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125813_ok : checkTreeNode 11 72 11 [1,0,6,8,4,7,9,0,2,3] [10] [] t125813 = true := by
  decide +kernel
def t125812 : CertTree := (.conflictDup 0 3 7 10)
theorem t125812_ok : checkTreeNode 11 72 11 [1,8,6,0,4,7,0,10,2,3] [] [] t125812 = true := by
  decide +kernel
def t125811 : CertTree := (.advance 4 6 t162160)
theorem t125811_ok : checkTreeNode 11 72 11 [1,8,6,0,4,7,10,0,2,3] [] [] t125811 = true := by
  dsimp only [t125811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162160_ok]
  decide +kernel
def t125810 : CertTree := (.conflictDup 1 3 3 5)
theorem t125810_ok : checkTreeNode 11 72 11 [1,8,6,10,4,7,0,0,2,3] [] [] t125810 = true := by
  decide +kernel
def t125809 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t125809_ok : checkTreeNode 11 72 11 [1,8,6,0,4,7,0,0,2,3] [10] [] t125809 = true := by
  decide +kernel
def t125808 : CertTree := (.advance 3 5 t162159)
theorem t125808_ok : checkTreeNode 11 72 11 [1,9,6,7,4,0,8,0,2,3] [] [] t125808 = true := by
  dsimp only [t125808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162159_ok]
  decide +kernel
def t125807 : CertTree := (.conflictDup 0 3 7 10)
theorem t125807_ok : checkTreeNode 11 72 11 [1,8,6,7,4,0,0,10,2,3] [] [] t125807 = true := by
  decide +kernel
def t125806 : CertTree := (.advance 3 5 t162158)
theorem t125806_ok : checkTreeNode 11 72 11 [1,8,6,7,4,0,10,0,2,3] [] [] t125806 = true := by
  dsimp only [t125806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162158_ok]
  decide +kernel
def t125805 : CertTree := (.conflictDup 1 3 4 6)
theorem t125805_ok : checkTreeNode 11 72 11 [1,8,6,7,4,10,0,0,2,3] [] [] t125805 = true := by
  decide +kernel
def t125804 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t125804_ok : checkTreeNode 11 72 11 [1,8,6,7,4,0,0,0,2,3] [10] [] t125804 = true := by
  decide +kernel
def t125803 : CertTree := (.branch false t162155 [(3,t162156),(5,t162157)])
theorem t125803_ok : checkTreeNode 11 72 11 [1,7,6,0,4,0,9,10,2,3] [] [] t125803 = true := by
  dsimp only [t125803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162155_ok,t162156_ok,t162157_ok]
  decide +kernel
def t125802 : CertTree := (.conflictDup 0 3 4 6)
theorem t125802_ok : checkTreeNode 11 72 11 [1,7,6,0,4,10,9,0,2,3] [] [] t125802 = true := by
  decide +kernel
def t125801 : CertTree := (.conflictDup 0 3 3 5)
theorem t125801_ok : checkTreeNode 11 72 11 [1,7,6,10,4,0,9,0,2,3] [] [] t125801 = true := by
  decide +kernel
def t125800 : CertTree := (.dual 2 [(1,p 0x4a103463142908)] [])
theorem t125800_ok : checkTreeNode 11 72 11 [1,7,6,0,4,0,9,0,2,3] [10] [] t125800 = true := by
  decide +kernel
def t86848 : CertTree := (.advance 3 5 t125841)
theorem t86848_ok : checkTreeNode 11 72 10 [1,0,0,6,4,0,8,7,2,3] [] [] t86848 = true := by
  dsimp only [t86848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125841_ok]
  decide +kernel
def t86847 : CertTree := (.advance 3 5 t125840)
theorem t86847_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,0,7,2,3] [] [] t86847 = true := by
  dsimp only [t86847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125840_ok]
  decide +kernel
def t86846 : CertTree := (.conflictDup 3 6 6 9)
theorem t86846_ok : checkTreeNode 11 72 10 [1,0,0,6,4,8,7,9,2,3] [] [] t86846 = true := by
  decide +kernel
def t86845 : CertTree := (.conflictDup 2 4 5 7)
theorem t86845_ok : checkTreeNode 11 72 10 [1,0,9,6,4,8,7,0,2,3] [] [] t86845 = true := by
  decide +kernel
def t86844 : CertTree := (.conflictDup 0 2 3 5)
theorem t86844_ok : checkTreeNode 11 72 10 [1,9,0,6,4,8,7,0,2,3] [] [] t86844 = true := by
  decide +kernel
def t86843 : CertTree := (.dual 28 [(1,p 0x2a520e290614828941079e3882),(1,p 0x2a520e290614828941079a3082)] [])
theorem t86843_ok : checkTreeNode 11 72 10 [1,0,0,6,4,8,7,0,2,3] [9] [] t86843 = true := by
  decide +kernel
def t86842 : CertTree := (.conflictDup 2 4 7 10)
theorem t86842_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,7,9,2,3] [] [] t86842 = true := by
  decide +kernel
def t86841 : CertTree := (.advance 3 5 t125839)
theorem t86841_ok : checkTreeNode 11 72 10 [1,0,8,6,4,9,7,0,2,3] [] [] t86841 = true := by
  dsimp only [t86841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125839_ok]
  decide +kernel
def t86840 : CertTree := (.conflictDup 0 2 3 5)
theorem t86840_ok : checkTreeNode 11 72 10 [1,9,8,6,4,0,7,0,2,3] [] [] t86840 = true := by
  decide +kernel
def t86839 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t86839_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,7,0,2,3] [9] [] t86839 = true := by
  decide +kernel
def t86838 : CertTree := (.advance 3 5 t125838)
theorem t86838_ok : checkTreeNode 11 72 10 [1,8,0,6,4,0,7,0,2,3] [] [] t86838 = true := by
  dsimp only [t86838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125838_ok]
  decide +kernel
def t86837 : CertTree := (.conflictDup 4 6 7 9)
theorem t86837_ok : checkTreeNode 11 72 10 [1,0,0,6,4,7,8,9,2,3] [] [] t86837 = true := by
  decide +kernel
def t86836 : CertTree := (.conflictDup 2 4 5 7)
theorem t86836_ok : checkTreeNode 11 72 10 [1,0,9,6,4,7,8,0,2,3] [] [] t86836 = true := by
  decide +kernel
def t86835 : CertTree := (.conflictDup 0 2 3 5)
theorem t86835_ok : checkTreeNode 11 72 10 [1,9,0,6,4,7,8,0,2,3] [] [] t86835 = true := by
  decide +kernel
def t86834 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86834_ok : checkTreeNode 11 72 10 [1,0,0,6,4,7,8,0,2,3] [9] [] t86834 = true := by
  decide +kernel
def t86833 : CertTree := (.conflictDup 2 4 7 10)
theorem t86833_ok : checkTreeNode 11 72 10 [1,0,8,6,4,7,0,9,2,3] [] [] t86833 = true := by
  decide +kernel
def t86832 : CertTree := (.advance 3 5 t125837)
theorem t86832_ok : checkTreeNode 11 72 10 [1,0,8,6,4,7,9,0,2,3] [] [] t86832 = true := by
  dsimp only [t86832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125837_ok]
  decide +kernel
def t86831 : CertTree := (.conflictDup 1 3 3 6)
theorem t86831_ok : checkTreeNode 11 72 10 [1,9,8,6,4,7,0,0,2,3] [] [] t86831 = true := by
  decide +kernel
def t86830 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86830_ok : checkTreeNode 11 72 10 [1,0,8,6,4,7,0,0,2,3] [9] [] t86830 = true := by
  decide +kernel
def t86829 : CertTree := (.advance 3 5 t125836)
theorem t86829_ok : checkTreeNode 11 72 10 [1,8,0,6,4,7,0,0,2,3] [] [] t86829 = true := by
  dsimp only [t86829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125836_ok]
  decide +kernel
def t86828 : CertTree := (.conflictDup 2 5 6 8)
theorem t86828_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,8,9,2,3] [] [] t86828 = true := by
  decide +kernel
def t86827 : CertTree := (.conflictDup 2 5 5 7)
theorem t86827_ok : checkTreeNode 11 72 10 [1,0,7,6,4,9,8,0,2,3] [] [] t86827 = true := by
  decide +kernel
def t86826 : CertTree := (.conflictDup 0 2 3 5)
theorem t86826_ok : checkTreeNode 11 72 10 [1,9,7,6,4,0,8,0,2,3] [] [] t86826 = true := by
  decide +kernel
def t86825 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86825_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,8,0,2,3] [9] [] t86825 = true := by
  decide +kernel
def t86824 : CertTree := (.dual 2 [(1,p 0x1ce70a1082),(1,p 0x39ce)] [])
theorem t86824_ok : checkTreeNode 11 72 10 [1,0,7,6,4,8,0,9,2,3] [] [] t86824 = true := by
  decide +kernel
def t86823 : CertTree := (.conflictDup 2 5 5 7)
theorem t86823_ok : checkTreeNode 11 72 10 [1,0,7,6,4,8,9,0,2,3] [] [] t86823 = true := by
  decide +kernel
def t86822 : CertTree := (.conflictDup 0 2 3 5)
theorem t86822_ok : checkTreeNode 11 72 10 [1,9,7,6,4,8,0,0,2,3] [] [] t86822 = true := by
  decide +kernel
def t86821 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86821_ok : checkTreeNode 11 72 10 [1,0,7,6,4,8,0,0,2,3] [9] [] t86821 = true := by
  decide +kernel
def t86820 : CertTree := (.advance 3 5 t125835)
theorem t86820_ok : checkTreeNode 11 72 10 [1,8,7,6,4,0,0,0,2,3] [] [] t86820 = true := by
  dsimp only [t86820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125835_ok]
  decide +kernel
def t86819 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t86819_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,0,9,2,3] [] [] t86819 = true := by
  decide +kernel
def t86818 : CertTree := (.advance 3 5 t125834)
theorem t86818_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,9,0,2,3] [] [] t86818 = true := by
  dsimp only [t86818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125834_ok]
  decide +kernel
def t86817 : CertTree := (.advance 3 5 t125833)
theorem t86817_ok : checkTreeNode 11 72 10 [1,7,0,6,4,9,0,0,2,3] [] [] t86817 = true := by
  dsimp only [t86817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125833_ok]
  decide +kernel
def t86816 : CertTree := (.advance 3 5 t125832)
theorem t86816_ok : checkTreeNode 11 72 10 [1,7,9,6,4,0,0,0,2,3] [] [] t86816 = true := by
  dsimp only [t86816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125832_ok]
  decide +kernel
def t86815 : CertTree := (.dual 9999 [(714,p 0x5553c731431882c518828c2),(2857,p 0x4cf34631418c6),(715,p 0x3c631818c6)] [])
theorem t86815_ok : checkTreeNode 11 72 10 [1,7,0,6,4,0,0,0,2,3] [9] [] t86815 = true := by
  decide +kernel
def t86814 : CertTree := (.branch false t125828 [(1,t125829),(3,t125830),(5,t125831)])
theorem t86814_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,8,7,2,3] [] [] t86814 = true := by
  dsimp only [t86814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125828_ok,t125829_ok,t125830_ok,t125831_ok]
  decide +kernel
def t86813 : CertTree := (.conflictDup 4 6 7 10)
theorem t86813_ok : checkTreeNode 11 72 10 [1,0,6,0,4,9,7,8,2,3] [] [] t86813 = true := by
  decide +kernel
def t86812 : CertTree := (.conflictDup 3 5 7 10)
theorem t86812_ok : checkTreeNode 11 72 10 [1,0,6,9,4,0,7,8,2,3] [] [] t86812 = true := by
  decide +kernel
def t86811 : CertTree := (.conflictDup 0 2 7 9)
theorem t86811_ok : checkTreeNode 11 72 10 [1,9,6,0,4,0,7,8,2,3] [] [] t86811 = true := by
  decide +kernel
def t86810 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t86810_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,7,8,2,3] [9] [] t86810 = true := by
  decide +kernel
def t86809 : CertTree := (.branch false t125825 [(1,t125826),(3,t125827)])
theorem t86809_ok : checkTreeNode 11 72 10 [1,0,6,0,4,8,7,9,2,3] [] [] t86809 = true := by
  dsimp only [t86809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125825_ok,t125826_ok,t125827_ok]
  decide +kernel
def t86808 : CertTree := (.conflictDup 2 4 5 7)
theorem t86808_ok : checkTreeNode 11 72 10 [1,0,6,9,4,8,7,0,2,3] [] [] t86808 = true := by
  decide +kernel
def t86807 : CertTree := (.conflictDup 1 3 5 7)
theorem t86807_ok : checkTreeNode 11 72 10 [1,9,6,0,4,8,7,0,2,3] [] [] t86807 = true := by
  decide +kernel
def t86806 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t86806_ok : checkTreeNode 11 72 10 [1,0,6,0,4,8,7,0,2,3] [9] [] t86806 = true := by
  decide +kernel
def t86805 : CertTree := (.conflictDup 2 4 7 10)
theorem t86805_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,7,9,2,3] [] [] t86805 = true := by
  decide +kernel
def t86804 : CertTree := (.branch false t125822 [(1,t125823),(7,t125824)])
theorem t86804_ok : checkTreeNode 11 72 10 [1,0,6,8,4,9,7,0,2,3] [] [] t86804 = true := by
  dsimp only [t86804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125822_ok,t125823_ok,t125824_ok]
  decide +kernel
def t86803 : CertTree := (.advance 0 2 t125821)
theorem t86803_ok : checkTreeNode 11 72 10 [1,9,6,8,4,0,7,0,2,3] [] [] t86803 = true := by
  dsimp only [t86803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125821_ok]
  decide +kernel
def t86802 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t86802_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,7,0,2,3] [9] [] t86802 = true := by
  decide +kernel
def t86801 : CertTree := (.branch false t125817 [(3,t125818),(5,t125819),(7,t125820)])
theorem t86801_ok : checkTreeNode 11 72 10 [1,8,6,0,4,0,7,0,2,3] [] [] t86801 = true := by
  dsimp only [t86801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125817_ok,t125818_ok,t125819_ok,t125820_ok]
  decide +kernel
def t86800 : CertTree := (.advance 7 9 t125816)
theorem t86800_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,9,8,2,3] [] [] t86800 = true := by
  dsimp only [t86800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125816_ok]
  decide +kernel
def t86799 : CertTree := (.conflictDup 3 5 7 10)
theorem t86799_ok : checkTreeNode 11 72 10 [1,0,6,9,4,7,0,8,2,3] [] [] t86799 = true := by
  decide +kernel
def t86798 : CertTree := (.conflictDup 0 2 7 9)
theorem t86798_ok : checkTreeNode 11 72 10 [1,9,6,0,4,7,0,8,2,3] [] [] t86798 = true := by
  decide +kernel
def t86797 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t86797_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,0,8,2,3] [9] [] t86797 = true := by
  decide +kernel
def t86796 : CertTree := (.conflictDup 4 6 7 9)
theorem t86796_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,8,9,2,3] [] [] t86796 = true := by
  decide +kernel
def t86795 : CertTree := (.conflictDup 2 4 5 7)
theorem t86795_ok : checkTreeNode 11 72 10 [1,0,6,9,4,7,8,0,2,3] [] [] t86795 = true := by
  decide +kernel
def t86794 : CertTree := (.conflictDup 1 3 5 7)
theorem t86794_ok : checkTreeNode 11 72 10 [1,9,6,0,4,7,8,0,2,3] [] [] t86794 = true := by
  decide +kernel
def t86793 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t86793_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,8,0,2,3] [9] [] t86793 = true := by
  decide +kernel
def t86792 : CertTree := (.conflictDup 2 4 7 10)
theorem t86792_ok : checkTreeNode 11 72 10 [1,0,6,8,4,7,0,9,2,3] [] [] t86792 = true := by
  decide +kernel
def t86791 : CertTree := (.branch false t125813 [(1,t125814),(7,t125815)])
theorem t86791_ok : checkTreeNode 11 72 10 [1,0,6,8,4,7,9,0,2,3] [] [] t86791 = true := by
  dsimp only [t86791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125813_ok,t125814_ok,t125815_ok]
  decide +kernel
def t86790 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t86790_ok : checkTreeNode 11 72 10 [1,9,6,8,4,7,0,0,2,3] [] [] t86790 = true := by
  decide +kernel
def t86789 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86789_ok : checkTreeNode 11 72 10 [1,0,6,8,4,7,0,0,2,3] [9] [] t86789 = true := by
  decide +kernel
def t86788 : CertTree := (.branch false t125809 [(3,t125810),(6,t125811),(7,t125812)])
theorem t86788_ok : checkTreeNode 11 72 10 [1,8,6,0,4,7,0,0,2,3] [] [] t86788 = true := by
  dsimp only [t86788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125809_ok,t125810_ok,t125811_ok,t125812_ok]
  decide +kernel
def t86787 : CertTree := (.conflictDup 3 5 7 9)
theorem t86787_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,8,9,2,3] [] [] t86787 = true := by
  decide +kernel
def t86786 : CertTree := (.conflictDup 2 5 5 7)
theorem t86786_ok : checkTreeNode 11 72 10 [1,0,6,7,4,9,8,0,2,3] [] [] t86786 = true := by
  decide +kernel
def t86785 : CertTree := (.advance 0 2 t125808)
theorem t86785_ok : checkTreeNode 11 72 10 [1,9,6,7,4,0,8,0,2,3] [] [] t86785 = true := by
  dsimp only [t86785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125808_ok]
  decide +kernel
def t86784 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86784_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,8,0,2,3] [9] [] t86784 = true := by
  decide +kernel
def t86783 : CertTree := (.conflictDup 3 5 7 9)
theorem t86783_ok : checkTreeNode 11 72 10 [1,0,6,7,4,8,0,9,2,3] [] [] t86783 = true := by
  decide +kernel
def t86782 : CertTree := (.conflictDup 2 5 5 7)
theorem t86782_ok : checkTreeNode 11 72 10 [1,0,6,7,4,8,9,0,2,3] [] [] t86782 = true := by
  decide +kernel
def t86781 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t86781_ok : checkTreeNode 11 72 10 [1,9,6,7,4,8,0,0,2,3] [] [] t86781 = true := by
  decide +kernel
def t86780 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86780_ok : checkTreeNode 11 72 10 [1,0,6,7,4,8,0,0,2,3] [9] [] t86780 = true := by
  decide +kernel
def t86779 : CertTree := (.branch false t125804 [(5,t125805),(6,t125806),(7,t125807)])
theorem t86779_ok : checkTreeNode 11 72 10 [1,8,6,7,4,0,0,0,2,3] [] [] t86779 = true := by
  dsimp only [t86779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125804_ok,t125805_ok,t125806_ok,t125807_ok]
  decide +kernel
def t86778 : CertTree := (.conflictDup 0 3 7 10)
theorem t86778_ok : checkTreeNode 11 72 10 [1,7,6,0,4,0,0,9,2,3] [] [] t86778 = true := by
  decide +kernel
def t86777 : CertTree := (.branch false t125800 [(3,t125801),(5,t125802),(7,t125803)])
theorem t86777_ok : checkTreeNode 11 72 10 [1,7,6,0,4,0,9,0,2,3] [] [] t86777 = true := by
  dsimp only [t86777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125800_ok,t125801_ok,t125802_ok,t125803_ok]
  decide +kernel
def t86776 : CertTree := (.conflictDup 1 3 4 6)
theorem t86776_ok : checkTreeNode 11 72 10 [1,7,6,0,4,9,0,0,2,3] [] [] t86776 = true := by
  decide +kernel
def t86775 : CertTree := (.conflictDup 1 3 3 5)
theorem t86775_ok : checkTreeNode 11 72 10 [1,7,6,9,4,0,0,0,2,3] [] [] t86775 = true := by
  decide +kernel
def t86774 : CertTree := (.dual 10000 [(1667,p 0x153cf18c5162106),(1666,p 0x54f3463142908),(1667,p 0x3c63182108)] [])
theorem t86774_ok : checkTreeNode 11 72 10 [1,7,6,0,4,0,0,0,2,3] [9] [] t86774 = true := by
  decide +kernel
def t52165 : CertTree := (.advance 7 9 t86848)
theorem t52165_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,8,7,2,3] [] [] t52165 = true := by
  dsimp only [t52165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86848_ok]
  decide +kernel
def t52164 : CertTree := (.conflictDup 4 6 7 10)
theorem t52164_ok : checkTreeNode 11 72 9 [1,0,0,6,4,8,0,7,2,3] [] [] t52164 = true := by
  decide +kernel
def t52163 : CertTree := (.advance 7 9 t86847)
theorem t52163_ok : checkTreeNode 11 72 9 [1,0,8,6,4,0,0,7,2,3] [] [] t52163 = true := by
  dsimp only [t52163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86847_ok]
  decide +kernel
def t52162 : CertTree := (.conflictDup 0 2 7 9)
theorem t52162_ok : checkTreeNode 11 72 9 [1,8,0,6,4,0,0,7,2,3] [] [] t52162 = true := by
  decide +kernel
def t52161 : CertTree := (.dual 2 [(1,p 0x44631838a1082),(1,p 0x631818c6)] [])
theorem t52161_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,0,7,2,3] [8] [] t52161 = true := by
  decide +kernel
def t52160 : CertTree := (.conflictDup 3 5 7 9)
theorem t52160_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,7,8,2,3] [] [] t52160 = true := by
  decide +kernel
def t52159 : CertTree := (.branch false t86843 [(1,t86844),(2,t86845),(7,t86846)])
theorem t52159_ok : checkTreeNode 11 72 9 [1,0,0,6,4,8,7,0,2,3] [] [] t52159 = true := by
  dsimp only [t52159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86843_ok,t86844_ok,t86845_ok,t86846_ok]
  decide +kernel
def t52158 : CertTree := (.branch false t86839 [(1,t86840),(5,t86841),(7,t86842)])
theorem t52158_ok : checkTreeNode 11 72 9 [1,0,8,6,4,0,7,0,2,3] [] [] t52158 = true := by
  dsimp only [t52158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86839_ok,t86840_ok,t86841_ok,t86842_ok]
  decide +kernel
def t52157 : CertTree := (.advance 0 2 t86838)
theorem t52157_ok : checkTreeNode 11 72 9 [1,8,0,6,4,0,7,0,2,3] [] [] t52157 = true := by
  dsimp only [t52157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86838_ok]
  decide +kernel
def t52156 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t52156_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,7,0,2,3] [8] [] t52156 = true := by
  decide +kernel
def t52155 : CertTree := (.conflictDup 3 5 7 9)
theorem t52155_ok : checkTreeNode 11 72 9 [1,0,0,6,4,7,0,8,2,3] [] [] t52155 = true := by
  decide +kernel
def t52154 : CertTree := (.branch false t86834 [(1,t86835),(2,t86836),(7,t86837)])
theorem t52154_ok : checkTreeNode 11 72 9 [1,0,0,6,4,7,8,0,2,3] [] [] t52154 = true := by
  dsimp only [t52154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86834_ok,t86835_ok,t86836_ok,t86837_ok]
  decide +kernel
def t52153 : CertTree := (.branch false t86830 [(1,t86831),(6,t86832),(7,t86833)])
theorem t52153_ok : checkTreeNode 11 72 9 [1,0,8,6,4,7,0,0,2,3] [] [] t52153 = true := by
  dsimp only [t52153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86830_ok,t86831_ok,t86832_ok,t86833_ok]
  decide +kernel
def t52152 : CertTree := (.advance 0 2 t86829)
theorem t52152_ok : checkTreeNode 11 72 9 [1,8,0,6,4,7,0,0,2,3] [] [] t52152 = true := by
  dsimp only [t52152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86829_ok]
  decide +kernel
def t52151 : CertTree := (.dual 10000 [(417,p 0x55528e61072873906962882),(416,p 0x55524e60e72873906962882),(834,p 0x54739c48a1082),(833,p 0x1ce70a1082)] [])
theorem t52151_ok : checkTreeNode 11 72 9 [1,0,0,6,4,7,0,0,2,3] [8] [] t52151 = true := by
  decide +kernel
def t52150 : CertTree := (.conflictDup 2 4 7 10)
theorem t52150_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,0,8,2,3] [] [] t52150 = true := by
  decide +kernel
def t52149 : CertTree := (.branch false t86825 [(1,t86826),(5,t86827),(7,t86828)])
theorem t52149_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,8,0,2,3] [] [] t52149 = true := by
  dsimp only [t52149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86825_ok,t86826_ok,t86827_ok,t86828_ok]
  decide +kernel
def t52148 : CertTree := (.branch false t86821 [(1,t86822),(6,t86823),(7,t86824)])
theorem t52148_ok : checkTreeNode 11 72 9 [1,0,7,6,4,8,0,0,2,3] [] [] t52148 = true := by
  dsimp only [t52148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86821_ok,t86822_ok,t86823_ok,t86824_ok]
  decide +kernel
def t52147 : CertTree := (.advance 0 2 t86820)
theorem t52147_ok : checkTreeNode 11 72 9 [1,8,7,6,4,0,0,0,2,3] [] [] t52147 = true := by
  dsimp only [t52147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86820_ok]
  decide +kernel
def t52146 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t52146_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,0,0,2,3] [8] [] t52146 = true := by
  decide +kernel
def t52145 : CertTree := (.branch false t86815 [(2,t86816),(5,t86817),(6,t86818),(7,t86819)])
theorem t52145_ok : checkTreeNode 11 72 9 [1,7,0,6,4,0,0,0,2,3] [] [] t52145 = true := by
  dsimp only [t52145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86815_ok,t86816_ok,t86817_ok,t86818_ok,t86819_ok]
  decide +kernel
def t52144 : CertTree := (.advance 7 9 t86814)
theorem t52144_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,8,7,2,3] [] [] t52144 = true := by
  dsimp only [t52144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86814_ok]
  decide +kernel
def t52143 : CertTree := (.conflictDup 4 6 7 10)
theorem t52143_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,0,7,2,3] [] [] t52143 = true := by
  decide +kernel
def t52142 : CertTree := (.conflictDup 3 5 7 10)
theorem t52142_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,0,7,2,3] [] [] t52142 = true := by
  decide +kernel
def t52141 : CertTree := (.conflictDup 0 2 7 9)
theorem t52141_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,0,7,2,3] [] [] t52141 = true := by
  decide +kernel
def t52140 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t52140_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,0,7,2,3] [8] [] t52140 = true := by
  decide +kernel
def t52139 : CertTree := (.branch false t86810 [(1,t86811),(3,t86812),(5,t86813)])
theorem t52139_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,7,8,2,3] [] [] t52139 = true := by
  dsimp only [t52139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86810_ok,t86811_ok,t86812_ok,t86813_ok]
  decide +kernel
def t52138 : CertTree := (.branch false t86806 [(1,t86807),(3,t86808),(7,t86809)])
theorem t52138_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,7,0,2,3] [] [] t52138 = true := by
  dsimp only [t52138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86806_ok,t86807_ok,t86808_ok,t86809_ok]
  decide +kernel
def t52137 : CertTree := (.branch false t86802 [(1,t86803),(5,t86804),(7,t86805)])
theorem t52137_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,7,0,2,3] [] [] t52137 = true := by
  dsimp only [t52137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86802_ok,t86803_ok,t86804_ok,t86805_ok]
  decide +kernel
def t52136 : CertTree := (.advance 0 2 t86801)
theorem t52136_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,7,0,2,3] [] [] t52136 = true := by
  dsimp only [t52136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86801_ok]
  decide +kernel
def t52135 : CertTree := (.dual 10000 [(333,p 0x54a41ca90628f1883162882),(1334,p 0x54941c78e628b14830e1882),(1000,p 0x318c10840a1082)] [])
theorem t52135_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,7,0,2,3] [8] [] t52135 = true := by
  decide +kernel
def t52134 : CertTree := (.branch false t86797 [(1,t86798),(3,t86799),(6,t86800)])
theorem t52134_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,0,8,2,3] [] [] t52134 = true := by
  dsimp only [t52134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86797_ok,t86798_ok,t86799_ok,t86800_ok]
  decide +kernel
def t52133 : CertTree := (.branch false t86793 [(1,t86794),(3,t86795),(7,t86796)])
theorem t52133_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,8,0,2,3] [] [] t52133 = true := by
  dsimp only [t52133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86793_ok,t86794_ok,t86795_ok,t86796_ok]
  decide +kernel
def t52132 : CertTree := (.branch false t86789 [(1,t86790),(6,t86791),(7,t86792)])
theorem t52132_ok : checkTreeNode 11 72 9 [1,0,6,8,4,7,0,0,2,3] [] [] t52132 = true := by
  dsimp only [t52132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86789_ok,t86790_ok,t86791_ok,t86792_ok]
  decide +kernel
def t52131 : CertTree := (.advance 0 2 t86788)
theorem t52131_ok : checkTreeNode 11 72 9 [1,8,6,0,4,7,0,0,2,3] [] [] t52131 = true := by
  dsimp only [t52131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86788_ok]
  decide +kernel
def t52130 : CertTree := (.dual 8 [(1,p 0x5531ce60e728b14830e1882),(1,p 0x54f1ce60e728b14830e1882)] [])
theorem t52130_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,0,0,2,3] [8] [] t52130 = true := by
  decide +kernel
def t52129 : CertTree := (.conflictDup 2 4 7 10)
theorem t52129_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,0,8,2,3] [] [] t52129 = true := by
  decide +kernel
def t52128 : CertTree := (.branch false t86784 [(1,t86785),(5,t86786),(7,t86787)])
theorem t52128_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,8,0,2,3] [] [] t52128 = true := by
  dsimp only [t52128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86784_ok,t86785_ok,t86786_ok,t86787_ok]
  decide +kernel
def t52127 : CertTree := (.branch false t86780 [(1,t86781),(6,t86782),(7,t86783)])
theorem t52127_ok : checkTreeNode 11 72 9 [1,0,6,7,4,8,0,0,2,3] [] [] t52127 = true := by
  dsimp only [t52127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86780_ok,t86781_ok,t86782_ok,t86783_ok]
  decide +kernel
def t52126 : CertTree := (.advance 0 2 t86779)
theorem t52126_ok : checkTreeNode 11 72 9 [1,8,6,7,4,0,0,0,2,3] [] [] t52126 = true := by
  dsimp only [t52126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86779_ok]
  decide +kernel
def t52125 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t52125_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,0,0,2,3] [8] [] t52125 = true := by
  decide +kernel
def t52124 : CertTree := (.branch false t86774 [(3,t86775),(5,t86776),(6,t86777),(7,t86778)])
theorem t52124_ok : checkTreeNode 11 72 9 [1,7,6,0,4,0,0,0,2,3] [] [] t52124 = true := by
  dsimp only [t52124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86774_ok,t86775_ok,t86776_ok,t86777_ok,t86778_ok]
  decide +kernel
def t26753 : CertTree := (.branch false t52161 [(1,t52162),(2,t52163),(5,t52164),(6,t52165)])
theorem t26753_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,0,7,2,3] [] [] t26753 = true := by
  dsimp only [t26753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52161_ok,t52162_ok,t52163_ok,t52164_ok,t52165_ok]
  decide +kernel
def t26752 : CertTree := (.branch false t52156 [(1,t52157),(2,t52158),(5,t52159),(7,t52160)])
theorem t26752_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,7,0,2,3] [] [] t26752 = true := by
  dsimp only [t26752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52156_ok,t52157_ok,t52158_ok,t52159_ok,t52160_ok]
  decide +kernel
def t26751 : CertTree := (.branch false t52151 [(1,t52152),(2,t52153),(6,t52154),(7,t52155)])
theorem t26751_ok : checkTreeNode 11 72 8 [1,0,0,6,4,7,0,0,2,3] [] [] t26751 = true := by
  dsimp only [t26751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52151_ok,t52152_ok,t52153_ok,t52154_ok,t52155_ok]
  decide +kernel
def t26750 : CertTree := (.branch false t52146 [(1,t52147),(5,t52148),(6,t52149),(7,t52150)])
theorem t26750_ok : checkTreeNode 11 72 8 [1,0,7,6,4,0,0,0,2,3] [] [] t26750 = true := by
  dsimp only [t26750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52146_ok,t52147_ok,t52148_ok,t52149_ok,t52150_ok]
  decide +kernel
def t26749 : CertTree := (.advance 0 2 t52145)
theorem t26749_ok : checkTreeNode 11 72 8 [1,7,0,6,4,0,0,0,2,3] [] [] t26749 = true := by
  dsimp only [t26749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52145_ok]
  decide +kernel
def t26748 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t26748_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,0,0,2,3] [7] [] t26748 = true := by
  decide +kernel
def t26747 : CertTree := (.branch false t52140 [(1,t52141),(3,t52142),(5,t52143),(6,t52144)])
theorem t26747_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,7,2,3] [] [] t26747 = true := by
  dsimp only [t26747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52140_ok,t52141_ok,t52142_ok,t52143_ok,t52144_ok]
  decide +kernel
def t26746 : CertTree := (.branch false t52135 [(1,t52136),(3,t52137),(5,t52138),(7,t52139)])
theorem t26746_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,7,0,2,3] [] [] t26746 = true := by
  dsimp only [t26746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52135_ok,t52136_ok,t52137_ok,t52138_ok,t52139_ok]
  decide +kernel
def t26745 : CertTree := (.branch false t52130 [(1,t52131),(3,t52132),(6,t52133),(7,t52134)])
theorem t26745_ok : checkTreeNode 11 72 8 [1,0,6,0,4,7,0,0,2,3] [] [] t26745 = true := by
  dsimp only [t26745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52130_ok,t52131_ok,t52132_ok,t52133_ok,t52134_ok]
  decide +kernel
def t26744 : CertTree := (.branch false t52125 [(1,t52126),(5,t52127),(6,t52128),(7,t52129)])
theorem t26744_ok : checkTreeNode 11 72 8 [1,0,6,7,4,0,0,0,2,3] [] [] t26744 = true := by
  dsimp only [t26744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52125_ok,t52126_ok,t52127_ok,t52128_ok,t52129_ok]
  decide +kernel
def t26743 : CertTree := (.advance 0 2 t52124)
theorem t26743_ok : checkTreeNode 11 72 8 [1,7,6,0,4,0,0,0,2,3] [] [] t26743 = true := by
  dsimp only [t26743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52124_ok]
  decide +kernel
def t26742 : CertTree := (.dual 8 [(1,p 0xaa678e628b14830e1882),(1,p 0xa9e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t26742_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,0,2,3] [7] [] t26742 = true := by
  decide +kernel
def t11032 : CertTree := (.branch false t26748 [(1,t26749),(2,t26750),(5,t26751),(6,t26752),(7,t26753)])
theorem t11032_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,0,0,2,3] [] [] t11032 = true := by
  dsimp only [t11032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26748_ok,t26749_ok,t26750_ok,t26751_ok,t26752_ok,t26753_ok]
  decide +kernel
def t11031 : CertTree := (.branch false t26742 [(1,t26743),(3,t26744),(5,t26745),(6,t26746),(7,t26747)])
theorem t11031_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,0,0,2,3] [] [] t11031 = true := by
  dsimp only [t11031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26742_ok,t26743_ok,t26744_ok,t26745_ok,t26746_ok,t26747_ok]
  decide +kernel
end Pure11L72
