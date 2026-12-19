import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211070 : CertTree := (.conflictDup 3 7 7 11)
theorem t211070_ok : checkTreeNode 12 85 18 [1,4,15,7,6,10,8,17,3,9,2] [] [] t211070 = true := by
  decide +kernel
def t211069 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211069_ok : checkTreeNode 12 85 18 [1,4,15,7,6,10,8,0,3,9,2] [17] [] t211069 = true := by
  decide +kernel
def t210713 : CertTree := (.branch false t211069 [(7,t211070)])
theorem t210713_ok : checkTreeNode 12 85 17 [1,4,15,7,6,10,8,0,3,9,2] [] [] t210713 = true := by
  dsimp only [t210713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211069_ok,t211070_ok]
  decide +kernel
def t209702 : CertTree := (.conflictDup 5 7 7 9)
theorem t209702_ok : checkTreeNode 12 85 16 [1,4,0,7,6,10,8,15,3,9,2] [] [] t209702 = true := by
  decide +kernel
def t209701 : CertTree := (.advance 4 6 t210713)
theorem t209701_ok : checkTreeNode 12 85 16 [1,4,15,7,6,10,8,0,3,9,2] [] [] t209701 = true := by
  dsimp only [t209701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210713_ok]
  decide +kernel
def t209700 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209700_ok : checkTreeNode 12 85 16 [1,4,0,7,6,10,8,0,3,9,2] [15] [] t209700 = true := by
  decide +kernel
def t209699 : CertTree := (.conflictDup 5 7 9 11)
theorem t209699_ok : checkTreeNode 12 85 16 [1,4,7,0,6,8,9,10,3,15,2] [] [] t209699 = true := by
  decide +kernel
def t209698 : CertTree := (.conflictDup 2 4 6 9)
theorem t209698_ok : checkTreeNode 12 85 16 [1,4,7,15,6,8,9,10,3,0,2] [] [] t209698 = true := by
  decide +kernel
def t209697 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t209697_ok : checkTreeNode 12 85 16 [1,4,7,0,6,8,9,10,3,0,2] [15] [] t209697 = true := by
  decide +kernel
def t206172 : CertTree := (.conflictDup 3 6 6 10)
theorem t206172_ok : checkTreeNode 12 85 15 [1,4,0,11,6,14,8,13,3,7,2] [] [] t206172 = true := by
  decide +kernel
def t206171 : CertTree := (.conflictDup 2 4 7 11)
theorem t206171_ok : checkTreeNode 12 85 15 [1,4,14,11,6,0,8,13,3,7,2] [] [] t206171 = true := by
  decide +kernel
def t206170 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206170_ok : checkTreeNode 12 85 15 [1,4,0,11,6,0,8,13,3,7,2] [14] [] t206170 = true := by
  decide +kernel
def t206169 : CertTree := (.conflictDup 3 5 7 9)
theorem t206169_ok : checkTreeNode 12 85 15 [1,4,0,11,6,13,8,14,3,7,2] [] [] t206169 = true := by
  decide +kernel
def t206168 : CertTree := (.conflictDup 0 3 4 6)
theorem t206168_ok : checkTreeNode 12 85 15 [1,4,14,11,6,13,8,0,3,7,2] [] [] t206168 = true := by
  decide +kernel
def t206167 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206167_ok : checkTreeNode 12 85 15 [1,4,0,11,6,13,8,0,3,7,2] [14] [] t206167 = true := by
  decide +kernel
def t206166 : CertTree := (.conflictDup 4 7 7 11)
theorem t206166_ok : checkTreeNode 12 85 15 [1,4,8,0,6,9,11,7,3,14,2] [] [] t206166 = true := by
  decide +kernel
def t206165 : CertTree := (.conflictDup 0 4 5 8)
theorem t206165_ok : checkTreeNode 12 85 15 [1,4,8,14,6,9,11,7,3,0,2] [] [] t206165 = true := by
  decide +kernel
def t206164 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t206164_ok : checkTreeNode 12 85 15 [1,4,8,0,6,9,11,7,3,0,2] [14] [] t206164 = true := by
  decide +kernel
def t206163 : CertTree := (.conflictDup 3 6 7 11)
theorem t206163_ok : checkTreeNode 12 85 15 [1,4,0,12,6,9,7,14,3,8,2] [] [] t206163 = true := by
  decide +kernel
def t206162 : CertTree := (.conflictDup 1 3 3 5)
theorem t206162_ok : checkTreeNode 12 85 15 [1,4,14,12,6,9,7,0,3,8,2] [] [] t206162 = true := by
  decide +kernel
def t206161 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206161_ok : checkTreeNode 12 85 15 [1,4,0,12,6,9,7,0,3,8,2] [14] [] t206161 = true := by
  decide +kernel
def t206160 : CertTree := (.conflictDup 3 6 7 11)
theorem t206160_ok : checkTreeNode 12 85 15 [1,4,0,9,6,12,7,14,3,8,2] [] [] t206160 = true := by
  decide +kernel
def t206159 : CertTree := (.conflictDup 0 3 5 7)
theorem t206159_ok : checkTreeNode 12 85 15 [1,4,14,9,6,12,7,0,3,8,2] [] [] t206159 = true := by
  decide +kernel
def t206158 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206158_ok : checkTreeNode 12 85 15 [1,4,0,9,6,12,7,0,3,8,2] [14] [] t206158 = true := by
  decide +kernel
def t206157 : CertTree := (.conflictDup 2 5 7 11)
theorem t206157_ok : checkTreeNode 12 85 15 [1,4,12,9,6,0,7,14,3,8,2] [] [] t206157 = true := by
  decide +kernel
def t206156 : CertTree := (.conflictDup 2 4 5 7)
theorem t206156_ok : checkTreeNode 12 85 15 [1,4,12,9,6,14,7,0,3,8,2] [] [] t206156 = true := by
  decide +kernel
def t206155 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206155_ok : checkTreeNode 12 85 15 [1,4,12,9,6,0,7,0,3,8,2] [14] [] t206155 = true := by
  decide +kernel
def t206154 : CertTree := (.branch false t209700 [(2,t209701),(7,t209702)])
theorem t206154_ok : checkTreeNode 12 85 15 [1,4,0,7,6,10,8,0,3,9,2] [] [] t206154 = true := by
  dsimp only [t206154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209700_ok,t209701_ok,t209702_ok]
  decide +kernel
def t206153 : CertTree := (.conflictDup 5 7 8 10)
theorem t206153_ok : checkTreeNode 12 85 15 [1,4,7,0,6,9,8,10,3,14,2] [] [] t206153 = true := by
  decide +kernel
def t206152 : CertTree := (.conflictDup 2 4 6 9)
theorem t206152_ok : checkTreeNode 12 85 15 [1,4,7,14,6,9,8,10,3,0,2] [] [] t206152 = true := by
  decide +kernel
def t206151 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t206151_ok : checkTreeNode 12 85 15 [1,4,7,0,6,9,8,10,3,0,2] [14] [] t206151 = true := by
  decide +kernel
def t206150 : CertTree := (.branch false t209697 [(3,t209698),(9,t209699)])
theorem t206150_ok : checkTreeNode 12 85 15 [1,4,7,0,6,8,9,10,3,0,2] [] [] t206150 = true := by
  dsimp only [t206150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209697_ok,t209698_ok,t209699_ok]
  decide +kernel
def t196725 : CertTree := (.conflictDup 4 7 7 11)
theorem t196725_ok : checkTreeNode 12 85 14 [1,4,0,0,6,11,8,13,3,7,2] [] [] t196725 = true := by
  decide +kernel
def t196724 : CertTree := (.conflictDup 3 5 5 7)
theorem t196724_ok : checkTreeNode 12 85 14 [1,4,0,13,6,11,8,0,3,7,2] [] [] t196724 = true := by
  decide +kernel
def t196723 : CertTree := (.conflictDup 1 3 4 6)
theorem t196723_ok : checkTreeNode 12 85 14 [1,4,13,0,6,11,8,0,3,7,2] [] [] t196723 = true := by
  decide +kernel
def t196722 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t196722_ok : checkTreeNode 12 85 14 [1,4,0,0,6,11,8,0,3,7,2] [13] [] t196722 = true := by
  decide +kernel
def t196721 : CertTree := (.branch false t206170 [(2,t206171),(5,t206172)])
theorem t196721_ok : checkTreeNode 12 85 14 [1,4,0,11,6,0,8,13,3,7,2] [] [] t196721 = true := by
  dsimp only [t196721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206170_ok,t206171_ok,t206172_ok]
  decide +kernel
def t196720 : CertTree := (.branch false t206167 [(2,t206168),(7,t206169)])
theorem t196720_ok : checkTreeNode 12 85 14 [1,4,0,11,6,13,8,0,3,7,2] [] [] t196720 = true := by
  dsimp only [t196720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206167_ok,t206168_ok,t206169_ok]
  decide +kernel
def t196719 : CertTree := (.conflictDup 1 3 3 5)
theorem t196719_ok : checkTreeNode 12 85 14 [1,4,13,11,6,0,8,0,3,7,2] [] [] t196719 = true := by
  decide +kernel
def t196718 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196718_ok : checkTreeNode 12 85 14 [1,4,0,11,6,0,8,0,3,7,2] [13] [] t196718 = true := by
  decide +kernel
def t196717 : CertTree := (.branch false t206164 [(3,t206165),(9,t206166)])
theorem t196717_ok : checkTreeNode 12 85 14 [1,4,8,0,6,9,11,7,3,0,2] [] [] t196717 = true := by
  dsimp only [t196717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206164_ok,t206165_ok,t206166_ok]
  decide +kernel
def t196716 : CertTree := (.branch false t206161 [(2,t206162),(7,t206163)])
theorem t196716_ok : checkTreeNode 12 85 14 [1,4,0,12,6,9,7,0,3,8,2] [] [] t196716 = true := by
  dsimp only [t196716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206161_ok,t206162_ok,t206163_ok]
  decide +kernel
def t196715 : CertTree := (.branch false t206158 [(2,t206159),(7,t206160)])
theorem t196715_ok : checkTreeNode 12 85 14 [1,4,0,9,6,12,7,0,3,8,2] [] [] t196715 = true := by
  dsimp only [t196715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206158_ok,t206159_ok,t206160_ok]
  decide +kernel
def t196714 : CertTree := (.branch false t206155 [(5,t206156),(7,t206157)])
theorem t196714_ok : checkTreeNode 12 85 14 [1,4,12,9,6,0,7,0,3,8,2] [] [] t196714 = true := by
  dsimp only [t196714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206155_ok,t206156_ok,t206157_ok]
  decide +kernel
def t196713 : CertTree := (.advance 8 11 t206154)
theorem t196713_ok : checkTreeNode 12 85 14 [1,4,0,7,6,10,8,0,3,9,2] [] [] t196713 = true := by
  dsimp only [t196713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206154_ok]
  decide +kernel
def t196712 : CertTree := (.branch false t206151 [(3,t206152),(9,t206153)])
theorem t196712_ok : checkTreeNode 12 85 14 [1,4,7,0,6,9,8,10,3,0,2] [] [] t196712 = true := by
  dsimp only [t196712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206151_ok,t206152_ok,t206153_ok]
  decide +kernel
def t196711 : CertTree := (.advance 4 6 t206150)
theorem t196711_ok : checkTreeNode 12 85 14 [1,4,7,0,6,8,9,10,3,0,2] [] [] t196711 = true := by
  dsimp only [t196711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206150_ok]
  decide +kernel
def t176653 : CertTree := (.branch false t196722 [(2,t196723),(3,t196724),(7,t196725)])
theorem t176653_ok : checkTreeNode 12 85 13 [1,4,0,0,6,11,8,0,3,7,2] [] [] t176653 = true := by
  dsimp only [t176653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196722_ok,t196723_ok,t196724_ok,t196725_ok]
  decide +kernel
def t176652 : CertTree := (.branch false t196718 [(2,t196719),(5,t196720),(7,t196721)])
theorem t176652_ok : checkTreeNode 12 85 13 [1,4,0,11,6,0,8,0,3,7,2] [] [] t176652 = true := by
  dsimp only [t176652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196718_ok,t196719_ok,t196720_ok,t196721_ok]
  decide +kernel
def t176651 : CertTree := (.advance 0 3 t196717)
theorem t176651_ok : checkTreeNode 12 85 13 [1,4,8,0,6,9,11,7,3,0,2] [] [] t176651 = true := by
  dsimp only [t176651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196717_ok]
  decide +kernel
def t176650 : CertTree := (.conflictDup 4 6 7 9)
theorem t176650_ok : checkTreeNode 12 85 13 [1,4,0,0,6,9,7,12,3,8,2] [] [] t176650 = true := by
  decide +kernel
def t176649 : CertTree := (.advance 8 11 t196716)
theorem t176649_ok : checkTreeNode 12 85 13 [1,4,0,12,6,9,7,0,3,8,2] [] [] t176649 = true := by
  dsimp only [t176649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196716_ok]
  decide +kernel
def t176648 : CertTree := (.conflictDup 1 3 5 7)
theorem t176648_ok : checkTreeNode 12 85 13 [1,4,12,0,6,9,7,0,3,8,2] [] [] t176648 = true := by
  decide +kernel
def t176647 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t176647_ok : checkTreeNode 12 85 13 [1,4,0,0,6,9,7,0,3,8,2] [12] [] t176647 = true := by
  decide +kernel
def t176646 : CertTree := (.conflictDup 3 5 7 9)
theorem t176646_ok : checkTreeNode 12 85 13 [1,4,0,9,6,0,7,12,3,8,2] [] [] t176646 = true := by
  decide +kernel
def t176645 : CertTree := (.advance 8 11 t196715)
theorem t176645_ok : checkTreeNode 12 85 13 [1,4,0,9,6,12,7,0,3,8,2] [] [] t176645 = true := by
  dsimp only [t176645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196715_ok]
  decide +kernel
def t176644 : CertTree := (.advance 8 11 t196714)
theorem t176644_ok : checkTreeNode 12 85 13 [1,4,12,9,6,0,7,0,3,8,2] [] [] t176644 = true := by
  dsimp only [t176644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196714_ok]
  decide +kernel
def t176643 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t176643_ok : checkTreeNode 12 85 13 [1,4,0,9,6,0,7,0,3,8,2] [12] [] t176643 = true := by
  decide +kernel
def t176642 : CertTree := (.advance 3 5 t196713)
theorem t176642_ok : checkTreeNode 12 85 13 [1,4,0,7,6,10,8,0,3,9,2] [] [] t176642 = true := by
  dsimp only [t176642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196713_ok]
  decide +kernel
def t176641 : CertTree := (.advance 7 9 t196712)
theorem t176641_ok : checkTreeNode 12 85 13 [1,4,7,0,6,9,8,10,3,0,2] [] [] t176641 = true := by
  dsimp only [t176641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196712_ok]
  decide +kernel
def t176640 : CertTree := (.advance 7 9 t196711)
theorem t176640_ok : checkTreeNode 12 85 13 [1,4,7,0,6,8,9,10,3,0,2] [] [] t176640 = true := by
  dsimp only [t176640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196711_ok]
  decide +kernel
def t143423 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t143423_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,8,11,3,7,2] [] [] t143423 = true := by
  decide +kernel
def t143422 : CertTree := (.advance 8 11 t176653)
theorem t143422_ok : checkTreeNode 12 85 12 [1,4,0,0,6,11,8,0,3,7,2] [] [] t143422 = true := by
  dsimp only [t143422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176653_ok]
  decide +kernel
def t143421 : CertTree := (.advance 8 11 t176652)
theorem t143421_ok : checkTreeNode 12 85 12 [1,4,0,11,6,0,8,0,3,7,2] [] [] t143421 = true := by
  dsimp only [t143421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176652_ok]
  decide +kernel
def t143420 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t143420_ok : checkTreeNode 12 85 12 [1,4,11,0,6,0,8,0,3,7,2] [] [] t143420 = true := by
  decide +kernel
def t143419 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t143419_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,8,0,3,7,2] [11] [] t143419 = true := by
  decide +kernel
def t143418 : CertTree := (.conflictDup 4 6 8 10)
theorem t143418_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,0,7,3,11,2] [] [] t143418 = true := by
  decide +kernel
def t143417 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t143417_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,11,7,3,0,2] [] [] t143417 = true := by
  decide +kernel
def t143416 : CertTree := (.conflictDup 1 3 3 5)
theorem t143416_ok : checkTreeNode 12 85 12 [1,4,11,9,6,8,0,7,3,0,2] [] [] t143416 = true := by
  decide +kernel
def t143415 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143415_ok : checkTreeNode 12 85 12 [1,4,0,9,6,8,0,7,3,0,2] [11] [] t143415 = true := by
  decide +kernel
def t143414 : CertTree := (.conflictDup 3 5 8 10)
theorem t143414_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,0,7,3,11,2] [] [] t143414 = true := by
  decide +kernel
def t143413 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t143413_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,11,7,3,0,2] [] [] t143413 = true := by
  decide +kernel
def t143412 : CertTree := (.conflictDup 1 3 4 6)
theorem t143412_ok : checkTreeNode 12 85 12 [1,4,11,8,6,9,0,7,3,0,2] [] [] t143412 = true := by
  decide +kernel
def t143411 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143411_ok : checkTreeNode 12 85 12 [1,4,0,8,6,9,0,7,3,0,2] [11] [] t143411 = true := by
  decide +kernel
def t143410 : CertTree := (.conflictDup 0 3 9 11)
theorem t143410_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,0,7,3,11,2] [] [] t143410 = true := by
  decide +kernel
def t143409 : CertTree := (.advance 1 3 t176651)
theorem t143409_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,11,7,3,0,2] [] [] t143409 = true := by
  dsimp only [t143409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176651_ok]
  decide +kernel
def t143408 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t143408_ok : checkTreeNode 12 85 12 [1,4,8,11,6,9,0,7,3,0,2] [] [] t143408 = true := by
  decide +kernel
def t143407 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143407_ok : checkTreeNode 12 85 12 [1,4,8,0,6,9,0,7,3,0,2] [11] [] t143407 = true := by
  decide +kernel
def t143406 : CertTree := (.branch false t176647 [(2,t176648),(3,t176649),(7,t176650)])
theorem t143406_ok : checkTreeNode 12 85 12 [1,4,0,0,6,9,7,0,3,8,2] [] [] t143406 = true := by
  dsimp only [t143406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176647_ok,t176648_ok,t176649_ok,t176650_ok]
  decide +kernel
def t143405 : CertTree := (.branch false t176643 [(2,t176644),(5,t176645),(7,t176646)])
theorem t143405_ok : checkTreeNode 12 85 12 [1,4,0,9,6,0,7,0,3,8,2] [] [] t143405 = true := by
  dsimp only [t143405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176643_ok,t176644_ok,t176645_ok,t176646_ok]
  decide +kernel
def t143404 : CertTree := (.advance 8 10 t176642)
theorem t143404_ok : checkTreeNode 12 85 12 [1,4,0,7,6,10,8,0,3,9,2] [] [] t143404 = true := by
  dsimp only [t143404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176642_ok]
  decide +kernel
def t143403 : CertTree := (.advance 0 3 t176641)
theorem t143403_ok : checkTreeNode 12 85 12 [1,4,7,0,6,9,8,10,3,0,2] [] [] t143403 = true := by
  dsimp only [t143403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176641_ok]
  decide +kernel
def t143402 : CertTree := (.advance 0 3 t176640)
theorem t143402_ok : checkTreeNode 12 85 12 [1,4,7,0,6,8,9,10,3,0,2] [] [] t143402 = true := by
  dsimp only [t143402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176640_ok]
  decide +kernel
def t104188 : CertTree := (.branch false t143419 [(2,t143420),(3,t143421),(5,t143422),(7,t143423)])
theorem t104188_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,8,0,3,7,2] [] [] t104188 = true := by
  dsimp only [t104188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143419_ok,t143420_ok,t143421_ok,t143422_ok,t143423_ok]
  decide +kernel
def t104187 : CertTree := (.branch false t143415 [(2,t143416),(6,t143417),(9,t143418)])
theorem t104187_ok : checkTreeNode 12 85 11 [1,4,0,9,6,8,0,7,3,0,2] [] [] t104187 = true := by
  dsimp only [t104187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143415_ok,t143416_ok,t143417_ok,t143418_ok]
  decide +kernel
def t104186 : CertTree := (.branch false t143411 [(2,t143412),(6,t143413),(9,t143414)])
theorem t104186_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,0,7,3,0,2] [] [] t104186 = true := by
  dsimp only [t104186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143411_ok,t143412_ok,t143413_ok,t143414_ok]
  decide +kernel
def t104185 : CertTree := (.branch false t143407 [(3,t143408),(6,t143409),(9,t143410)])
theorem t104185_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,0,7,3,0,2] [] [] t104185 = true := by
  dsimp only [t104185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143407_ok,t143408_ok,t143409_ok,t143410_ok]
  decide +kernel
def t104184 : CertTree := (.advance 8 10 t143406)
theorem t104184_ok : checkTreeNode 12 85 11 [1,4,0,0,6,9,7,0,3,8,2] [] [] t104184 = true := by
  dsimp only [t104184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143406_ok]
  decide +kernel
def t104183 : CertTree := (.advance 8 10 t143405)
theorem t104183_ok : checkTreeNode 12 85 11 [1,4,0,9,6,0,7,0,3,8,2] [] [] t104183 = true := by
  dsimp only [t104183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143405_ok]
  decide +kernel
def t104182 : CertTree := (.conflictDup 4 6 8 11)
theorem t104182_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,7,0,3,10,2] [] [] t104182 = true := by
  decide +kernel
def t104181 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104181_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,7,10,3,0,2] [] [] t104181 = true := by
  decide +kernel
def t104180 : CertTree := (.conflictDup 1 4 4 7)
theorem t104180_ok : checkTreeNode 12 85 11 [1,4,10,8,6,9,7,0,3,0,2] [] [] t104180 = true := by
  decide +kernel
def t104179 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104179_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,7,0,3,0,2] [10] [] t104179 = true := by
  decide +kernel
def t104178 : CertTree := (.conflictDup 1 3 9 11)
theorem t104178_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,7,0,3,10,2] [] [] t104178 = true := by
  decide +kernel
def t104177 : CertTree := (.conflictDup 0 3 7 9)
theorem t104177_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,7,10,3,0,2] [] [] t104177 = true := by
  decide +kernel
def t104176 : CertTree := (.conflictDup 3 5 5 7)
theorem t104176_ok : checkTreeNode 12 85 11 [1,4,8,10,6,9,7,0,3,0,2] [] [] t104176 = true := by
  decide +kernel
def t104175 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104175_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,7,0,3,0,2] [10] [] t104175 = true := by
  decide +kernel
def t104174 : CertTree := (.conflictDup 3 5 8 11)
theorem t104174_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,8,3,10,2] [] [] t104174 = true := by
  decide +kernel
def t104173 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t104173_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,10,8,3,0,2] [] [] t104173 = true := by
  decide +kernel
def t104172 : CertTree := (.conflictDup 0 3 3 5)
theorem t104172_ok : checkTreeNode 12 85 11 [1,4,10,9,6,7,0,8,3,0,2] [] [] t104172 = true := by
  decide +kernel
def t104171 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104171_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,8,3,0,2] [10] [] t104171 = true := by
  decide +kernel
def t104170 : CertTree := (.conflictDup 4 6 7 9)
theorem t104170_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,8,10,3,9,2] [] [] t104170 = true := by
  decide +kernel
def t104169 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t104169_ok : checkTreeNode 12 85 11 [1,4,0,10,6,7,8,0,3,9,2] [] [] t104169 = true := by
  decide +kernel
def t104168 : CertTree := (.conflictDup 1 3 8 11)
theorem t104168_ok : checkTreeNode 12 85 11 [1,4,10,0,6,7,8,0,3,9,2] [] [] t104168 = true := by
  decide +kernel
def t104167 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t104167_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,8,0,3,9,2] [10] [] t104167 = true := by
  decide +kernel
def t104166 : CertTree := (.conflictDup 7 9 9 11)
theorem t104166_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,9,3,10,2] [] [] t104166 = true := by
  decide +kernel
def t104165 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104165_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,10,9,3,0,2] [] [] t104165 = true := by
  decide +kernel
def t104164 : CertTree := (.conflictDup 1 3 3 5)
theorem t104164_ok : checkTreeNode 12 85 11 [1,4,10,8,6,7,0,9,3,0,2] [] [] t104164 = true := by
  decide +kernel
def t104163 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104163_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,9,3,0,2] [10] [] t104163 = true := by
  decide +kernel
def t104162 : CertTree := (.conflictDup 4 6 8 10)
theorem t104162_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,9,0,3,10,2] [] [] t104162 = true := by
  decide +kernel
def t104161 : CertTree := (.conflictDup 4 6 7 9)
theorem t104161_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,9,10,3,0,2] [] [] t104161 = true := by
  decide +kernel
def t104160 : CertTree := (.conflictDup 1 4 4 7)
theorem t104160_ok : checkTreeNode 12 85 11 [1,4,10,8,6,7,9,0,3,0,2] [] [] t104160 = true := by
  decide +kernel
def t104159 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104159_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,9,0,3,0,2] [10] [] t104159 = true := by
  decide +kernel
def t104158 : CertTree := (.conflictDup 4 6 8 11)
theorem t104158_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,8,3,10,2] [] [] t104158 = true := by
  decide +kernel
def t104157 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104157_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,10,8,3,0,2] [] [] t104157 = true := by
  decide +kernel
def t104156 : CertTree := (.conflictDup 0 3 4 6)
theorem t104156_ok : checkTreeNode 12 85 11 [1,4,10,7,6,9,0,8,3,0,2] [] [] t104156 = true := by
  decide +kernel
def t104155 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104155_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,8,3,0,2] [10] [] t104155 = true := by
  decide +kernel
def t104154 : CertTree := (.conflictDup 3 5 7 9)
theorem t104154_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,8,10,3,9,2] [] [] t104154 = true := by
  decide +kernel
def t104153 : CertTree := (.advance 9 11 t143404)
theorem t104153_ok : checkTreeNode 12 85 11 [1,4,0,7,6,10,8,0,3,9,2] [] [] t104153 = true := by
  dsimp only [t104153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143404_ok]
  decide +kernel
def t104152 : CertTree := (.conflictDup 1 3 8 11)
theorem t104152_ok : checkTreeNode 12 85 11 [1,4,10,7,6,0,8,0,3,9,2] [] [] t104152 = true := by
  decide +kernel
def t104151 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t104151_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,8,0,3,9,2] [10] [] t104151 = true := by
  decide +kernel
def t104150 : CertTree := (.conflictDup 7 9 9 11)
theorem t104150_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,8,9,3,10,2] [] [] t104150 = true := by
  decide +kernel
def t104149 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104149_ok : checkTreeNode 12 85 11 [1,4,0,7,6,10,8,9,3,0,2] [] [] t104149 = true := by
  decide +kernel
def t104148 : CertTree := (.conflictDup 2 4 6 8)
theorem t104148_ok : checkTreeNode 12 85 11 [1,4,10,7,6,0,8,9,3,0,2] [] [] t104148 = true := by
  decide +kernel
def t104147 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t104147_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,8,9,3,0,2] [10] [] t104147 = true := by
  decide +kernel
def t104146 : CertTree := (.conflictDup 4 6 8 11)
theorem t104146_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,8,0,3,10,2] [] [] t104146 = true := by
  decide +kernel
def t104145 : CertTree := (.conflictDup 3 5 7 9)
theorem t104145_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,8,10,3,0,2] [] [] t104145 = true := by
  decide +kernel
def t104144 : CertTree := (.conflictDup 2 4 5 7)
theorem t104144_ok : checkTreeNode 12 85 11 [1,4,10,7,6,9,8,0,3,0,2] [] [] t104144 = true := by
  decide +kernel
def t104143 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104143_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,8,0,3,0,2] [10] [] t104143 = true := by
  decide +kernel
def t104142 : CertTree := (.conflictDup 7 9 9 11)
theorem t104142_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,9,3,10,2] [] [] t104142 = true := by
  decide +kernel
def t104141 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104141_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,10,9,3,0,2] [] [] t104141 = true := by
  decide +kernel
def t104140 : CertTree := (.conflictDup 1 3 4 6)
theorem t104140_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,0,9,3,0,2] [] [] t104140 = true := by
  decide +kernel
def t104139 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104139_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,9,3,0,2] [10] [] t104139 = true := by
  decide +kernel
def t104138 : CertTree := (.conflictDup 3 5 8 10)
theorem t104138_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,9,0,3,10,2] [] [] t104138 = true := by
  decide +kernel
def t104137 : CertTree := (.conflictDup 3 5 7 9)
theorem t104137_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,9,10,3,0,2] [] [] t104137 = true := by
  decide +kernel
def t104136 : CertTree := (.conflictDup 2 4 5 7)
theorem t104136_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,9,0,3,0,2] [] [] t104136 = true := by
  decide +kernel
def t104135 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104135_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,9,0,3,0,2] [10] [] t104135 = true := by
  decide +kernel
def t104134 : CertTree := (.conflictDup 0 3 9 11)
theorem t104134_ok : checkTreeNode 12 85 11 [1,4,7,0,6,9,8,0,3,10,2] [] [] t104134 = true := by
  decide +kernel
def t104133 : CertTree := (.advance 1 3 t143403)
theorem t104133_ok : checkTreeNode 12 85 11 [1,4,7,0,6,9,8,10,3,0,2] [] [] t104133 = true := by
  dsimp only [t104133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143403_ok]
  decide +kernel
def t104132 : CertTree := (.conflictDup 2 4 5 7)
theorem t104132_ok : checkTreeNode 12 85 11 [1,4,7,10,6,9,8,0,3,0,2] [] [] t104132 = true := by
  decide +kernel
def t104131 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104131_ok : checkTreeNode 12 85 11 [1,4,7,0,6,9,8,0,3,0,2] [10] [] t104131 = true := by
  decide +kernel
def t104130 : CertTree := (.conflictDup 0 3 9 11)
theorem t104130_ok : checkTreeNode 12 85 11 [1,4,7,0,6,8,9,0,3,10,2] [] [] t104130 = true := by
  decide +kernel
def t104129 : CertTree := (.advance 1 3 t143402)
theorem t104129_ok : checkTreeNode 12 85 11 [1,4,7,0,6,8,9,10,3,0,2] [] [] t104129 = true := by
  dsimp only [t104129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143402_ok]
  decide +kernel
def t104128 : CertTree := (.conflictDup 2 4 5 7)
theorem t104128_ok : checkTreeNode 12 85 11 [1,4,7,10,6,8,9,0,3,0,2] [] [] t104128 = true := by
  decide +kernel
def t104127 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104127_ok : checkTreeNode 12 85 11 [1,4,7,0,6,8,9,0,3,0,2] [10] [] t104127 = true := by
  decide +kernel
def t66300 : CertTree := (.advance 8 10 t104188)
theorem t66300_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,8,0,3,7,2] [] [] t66300 = true := by
  dsimp only [t66300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104188_ok]
  decide +kernel
def t66299 : CertTree := (.conflictDup 4 6 8 11)
theorem t66299_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,7,3,9,2] [] [] t66299 = true := by
  decide +kernel
def t66298 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66298_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,9,7,3,0,2] [] [] t66298 = true := by
  decide +kernel
def t66297 : CertTree := (.advance 7 9 t104187)
theorem t66297_ok : checkTreeNode 12 85 10 [1,4,0,9,6,8,0,7,3,0,2] [] [] t66297 = true := by
  dsimp only [t66297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104187_ok]
  decide +kernel
def t66296 : CertTree := (.conflictDup 0 3 4 6)
theorem t66296_ok : checkTreeNode 12 85 10 [1,4,9,0,6,8,0,7,3,0,2] [] [] t66296 = true := by
  decide +kernel
def t66295 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t66295_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,7,3,0,2] [9] [] t66295 = true := by
  decide +kernel
def t66294 : CertTree := (.conflictDup 3 5 8 11)
theorem t66294_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,7,3,9,2] [] [] t66294 = true := by
  decide +kernel
def t66293 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66293_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,9,7,3,0,2] [] [] t66293 = true := by
  decide +kernel
def t66292 : CertTree := (.advance 7 9 t104186)
theorem t66292_ok : checkTreeNode 12 85 10 [1,4,0,8,6,9,0,7,3,0,2] [] [] t66292 = true := by
  dsimp only [t66292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104186_ok]
  decide +kernel
def t66291 : CertTree := (.conflictDup 0 3 3 5)
theorem t66291_ok : checkTreeNode 12 85 10 [1,4,9,8,6,0,0,7,3,0,2] [] [] t66291 = true := by
  decide +kernel
def t66290 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t66290_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,7,3,0,2] [9] [] t66290 = true := by
  decide +kernel
def t66289 : CertTree := (.conflictDup 1 3 8 10)
theorem t66289_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,0,7,3,9,2] [] [] t66289 = true := by
  decide +kernel
def t66288 : CertTree := (.dual 10002 [(909,p 0xb96a48b5205a8e4c931468a41852082902),(455,p 0x172d4916a40f1cc5162906)] [])
theorem t66288_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,9,7,3,0,2] [] [] t66288 = true := by
  decide +kernel
def t66287 : CertTree := (.advance 7 9 t104185)
theorem t66287_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,0,7,3,0,2] [] [] t66287 = true := by
  dsimp only [t66287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104185_ok]
  decide +kernel
def t66286 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t66286_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,0,7,3,0,2] [] [] t66286 = true := by
  decide +kernel
def t66285 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t66285_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,0,7,3,0,2] [9] [] t66285 = true := by
  decide +kernel
def t66284 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t66284_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,7,9,3,8,2] [] [] t66284 = true := by
  decide +kernel
def t66283 : CertTree := (.advance 9 11 t104184)
theorem t66283_ok : checkTreeNode 12 85 10 [1,4,0,0,6,9,7,0,3,8,2] [] [] t66283 = true := by
  dsimp only [t66283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104184_ok]
  decide +kernel
def t66282 : CertTree := (.advance 9 11 t104183)
theorem t66282_ok : checkTreeNode 12 85 10 [1,4,0,9,6,0,7,0,3,8,2] [] [] t66282 = true := by
  dsimp only [t66282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104183_ok]
  decide +kernel
def t66281 : CertTree := (.conflictDup 1 3 8 11)
theorem t66281_ok : checkTreeNode 12 85 10 [1,4,9,0,6,0,7,0,3,8,2] [] [] t66281 = true := by
  decide +kernel
def t66280 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t66280_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,7,0,3,8,2] [9] [] t66280 = true := by
  decide +kernel
def t66279 : CertTree := (.conflictDup 4 6 8 11)
theorem t66279_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,0,3,9,2] [] [] t66279 = true := by
  decide +kernel
def t66278 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66278_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,9,3,0,2] [] [] t66278 = true := by
  decide +kernel
def t66277 : CertTree := (.conflictDup 3 5 5 7)
theorem t66277_ok : checkTreeNode 12 85 10 [1,4,0,9,6,8,7,0,3,0,2] [] [] t66277 = true := by
  decide +kernel
def t66276 : CertTree := (.conflictDup 0 3 4 6)
theorem t66276_ok : checkTreeNode 12 85 10 [1,4,9,0,6,8,7,0,3,0,2] [] [] t66276 = true := by
  decide +kernel
def t66275 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66275_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,0,3,0,2] [9] [] t66275 = true := by
  decide +kernel
def t66274 : CertTree := (.conflictDup 3 5 8 11)
theorem t66274_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,7,0,3,9,2] [] [] t66274 = true := by
  decide +kernel
def t66273 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66273_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,7,9,3,0,2] [] [] t66273 = true := by
  decide +kernel
def t66272 : CertTree := (.branch false t104179 [(2,t104180),(7,t104181),(9,t104182)])
theorem t66272_ok : checkTreeNode 12 85 10 [1,4,0,8,6,9,7,0,3,0,2] [] [] t66272 = true := by
  dsimp only [t66272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104179_ok,t104180_ok,t104181_ok,t104182_ok]
  decide +kernel
def t66271 : CertTree := (.conflictDup 0 3 3 5)
theorem t66271_ok : checkTreeNode 12 85 10 [1,4,9,8,6,0,7,0,3,0,2] [] [] t66271 = true := by
  decide +kernel
def t66270 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66270_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,7,0,3,0,2] [9] [] t66270 = true := by
  decide +kernel
def t66269 : CertTree := (.conflictDup 1 3 8 10)
theorem t66269_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,0,3,9,2] [] [] t66269 = true := by
  decide +kernel
def t66268 : CertTree := (.conflictDup 1 3 7 9)
theorem t66268_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,9,3,0,2] [] [] t66268 = true := by
  decide +kernel
def t66267 : CertTree := (.branch false t104175 [(3,t104176),(7,t104177),(9,t104178)])
theorem t66267_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,7,0,3,0,2] [] [] t66267 = true := by
  dsimp only [t66267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104175_ok,t104176_ok,t104177_ok,t104178_ok]
  decide +kernel
def t66266 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66266_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,7,0,3,0,2] [] [] t66266 = true := by
  decide +kernel
def t66265 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66265_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,0,3,0,2] [9] [] t66265 = true := by
  decide +kernel
def t66264 : CertTree := (.conflictDup 7 9 9 11)
theorem t66264_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,8,3,9,2] [] [] t66264 = true := by
  decide +kernel
def t66263 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66263_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,9,8,3,0,2] [] [] t66263 = true := by
  decide +kernel
def t66262 : CertTree := (.branch false t104171 [(2,t104172),(6,t104173),(9,t104174)])
theorem t66262_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,0,8,3,0,2] [] [] t66262 = true := by
  dsimp only [t66262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104171_ok,t104172_ok,t104173_ok,t104174_ok]
  decide +kernel
def t66261 : CertTree := (.conflictDup 1 3 4 6)
theorem t66261_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,0,8,3,0,2] [] [] t66261 = true := by
  decide +kernel
def t66260 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t66260_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,8,3,0,2] [9] [] t66260 = true := by
  decide +kernel
def t66259 : CertTree := (.branch false t104167 [(2,t104168),(3,t104169),(7,t104170)])
theorem t66259_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,0,3,9,2] [] [] t66259 = true := by
  dsimp only [t66259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104167_ok,t104168_ok,t104169_ok,t104170_ok]
  decide +kernel
def t66258 : CertTree := (.dual 10002 [(654,p 0x2e5a922d4816a38f34518828c2),(94,p 0x2e5a922d4816a38f2c518828c2),(841,p 0xb96a48b1c318818c2),(93,p 0x172d491618c6),(94,p 0x2e5292)] [])
theorem t66258_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,9,3,0,2] [] [] t66258 = true := by
  decide +kernel
def t66257 : CertTree := (.conflictDup 3 5 5 7)
theorem t66257_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,8,0,3,0,2] [] [] t66257 = true := by
  decide +kernel
def t66256 : CertTree := (.conflictDup 1 3 4 6)
theorem t66256_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,8,0,3,0,2] [] [] t66256 = true := by
  decide +kernel
def t66255 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66255_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,0,3,0,2] [9] [] t66255 = true := by
  decide +kernel
def t66254 : CertTree := (.conflictDup 3 5 8 11)
theorem t66254_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,0,3,9,2] [] [] t66254 = true := by
  decide +kernel
def t66253 : CertTree := (.branch false t104163 [(2,t104164),(6,t104165),(9,t104166)])
theorem t66253_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,9,3,0,2] [] [] t66253 = true := by
  dsimp only [t66253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104163_ok,t104164_ok,t104165_ok,t104166_ok]
  decide +kernel
def t66252 : CertTree := (.branch false t104159 [(2,t104160),(7,t104161),(9,t104162)])
theorem t66252_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,9,0,3,0,2] [] [] t66252 = true := by
  dsimp only [t66252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104159_ok,t104160_ok,t104161_ok,t104162_ok]
  decide +kernel
def t66251 : CertTree := (.conflictDup 1 3 4 6)
theorem t66251_ok : checkTreeNode 12 85 10 [1,4,9,8,6,7,0,0,3,0,2] [] [] t66251 = true := by
  decide +kernel
def t66250 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66250_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,0,3,0,2] [9] [] t66250 = true := by
  decide +kernel
def t66249 : CertTree := (.conflictDup 7 9 9 11)
theorem t66249_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,8,3,9,2] [] [] t66249 = true := by
  decide +kernel
def t66248 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66248_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,9,8,3,0,2] [] [] t66248 = true := by
  decide +kernel
def t66247 : CertTree := (.branch false t104155 [(2,t104156),(6,t104157),(9,t104158)])
theorem t66247_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,0,8,3,0,2] [] [] t66247 = true := by
  dsimp only [t66247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104155_ok,t104156_ok,t104157_ok,t104158_ok]
  decide +kernel
def t66246 : CertTree := (.conflictDup 1 3 3 5)
theorem t66246_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,0,8,3,0,2] [] [] t66246 = true := by
  decide +kernel
def t66245 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t66245_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,8,3,0,2] [9] [] t66245 = true := by
  decide +kernel
def t66244 : CertTree := (.branch false t104151 [(2,t104152),(5,t104153),(7,t104154)])
theorem t66244_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,8,0,3,9,2] [] [] t66244 = true := by
  dsimp only [t66244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104151_ok,t104152_ok,t104153_ok,t104154_ok]
  decide +kernel
def t66243 : CertTree := (.branch false t104147 [(2,t104148),(5,t104149),(9,t104150)])
theorem t66243_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,8,9,3,0,2] [] [] t66243 = true := by
  dsimp only [t66243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104147_ok,t104148_ok,t104149_ok,t104150_ok]
  decide +kernel
def t66242 : CertTree := (.branch false t104143 [(2,t104144),(7,t104145),(9,t104146)])
theorem t66242_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,8,0,3,0,2] [] [] t66242 = true := by
  dsimp only [t66242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104143_ok,t104144_ok,t104145_ok,t104146_ok]
  decide +kernel
def t66241 : CertTree := (.conflictDup 1 3 3 5)
theorem t66241_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,8,0,3,0,2] [] [] t66241 = true := by
  decide +kernel
def t66240 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66240_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,8,0,3,0,2] [9] [] t66240 = true := by
  decide +kernel
def t66239 : CertTree := (.conflictDup 4 6 8 11)
theorem t66239_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,0,3,9,2] [] [] t66239 = true := by
  decide +kernel
def t66238 : CertTree := (.branch false t104139 [(2,t104140),(6,t104141),(9,t104142)])
theorem t66238_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,9,3,0,2] [] [] t66238 = true := by
  dsimp only [t66238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104139_ok,t104140_ok,t104141_ok,t104142_ok]
  decide +kernel
def t66237 : CertTree := (.branch false t104135 [(2,t104136),(7,t104137),(9,t104138)])
theorem t66237_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,9,0,3,0,2] [] [] t66237 = true := by
  dsimp only [t66237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104135_ok,t104136_ok,t104137_ok,t104138_ok]
  decide +kernel
def t66236 : CertTree := (.conflictDup 0 3 4 6)
theorem t66236_ok : checkTreeNode 12 85 10 [1,4,9,7,6,8,0,0,3,0,2] [] [] t66236 = true := by
  decide +kernel
def t66235 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66235_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,0,3,0,2] [9] [] t66235 = true := by
  decide +kernel
def t66234 : CertTree := (.conflictDup 1 3 9 11)
theorem t66234_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,8,0,3,9,2] [] [] t66234 = true := by
  decide +kernel
def t66233 : CertTree := (.conflictDup 0 3 7 9)
theorem t66233_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,8,9,3,0,2] [] [] t66233 = true := by
  decide +kernel
def t66232 : CertTree := (.branch false t104131 [(3,t104132),(7,t104133),(9,t104134)])
theorem t66232_ok : checkTreeNode 12 85 10 [1,4,7,0,6,9,8,0,3,0,2] [] [] t66232 = true := by
  dsimp only [t66232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104131_ok,t104132_ok,t104133_ok,t104134_ok]
  decide +kernel
def t66231 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66231_ok : checkTreeNode 12 85 10 [1,4,7,9,6,0,8,0,3,0,2] [] [] t66231 = true := by
  decide +kernel
def t66230 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66230_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,8,0,3,0,2] [9] [] t66230 = true := by
  decide +kernel
def t66229 : CertTree := (.conflictDup 1 3 9 11)
theorem t66229_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,0,3,9,2] [] [] t66229 = true := by
  decide +kernel
def t66228 : CertTree := (.conflictDup 0 3 7 9)
theorem t66228_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,9,3,0,2] [] [] t66228 = true := by
  decide +kernel
def t66227 : CertTree := (.branch false t104127 [(3,t104128),(7,t104129),(9,t104130)])
theorem t66227_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,9,0,3,0,2] [] [] t66227 = true := by
  dsimp only [t66227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104127_ok,t104128_ok,t104129_ok,t104130_ok]
  decide +kernel
def t66226 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t66226_ok : checkTreeNode 12 85 10 [1,4,7,9,6,8,0,0,3,0,2] [] [] t66226 = true := by
  decide +kernel
def t66225 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66225_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,0,3,0,2] [9] [] t66225 = true := by
  decide +kernel
def t35579 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t35579_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,8,3,7,2] [] [] t35579 = true := by
  decide +kernel
def t35578 : CertTree := (.advance 9 11 t66300)
theorem t35578_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,8,0,3,7,2] [] [] t35578 = true := by
  dsimp only [t35578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66300_ok]
  decide +kernel
def t35577 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t35577_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,0,0,3,7,2] [] [] t35577 = true := by
  decide +kernel
def t35576 : CertTree := (.dual 5 [(1,p 0x99e318c24318818c2),(1,p 0x113c631818c6),(2,p 0x89e318c),(1,p 0x1e318c)] [])
theorem t35576_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,0,0,3,7,2] [] [] t35576 = true := by
  decide +kernel
def t35575 : CertTree := (.conflictDup 1 3 8 11)
theorem t35575_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,0,0,3,7,2] [] [] t35575 = true := by
  decide +kernel
def t35574 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t35574_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,0,3,7,2] [8] [] t35574 = true := by
  decide +kernel
def t35573 : CertTree := (.conflictDup 7 9 9 11)
theorem t35573_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,7,3,8,2] [] [] t35573 = true := by
  decide +kernel
def t35572 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35572_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,8,7,3,0,2] [] [] t35572 = true := by
  decide +kernel
def t35571 : CertTree := (.branch false t66295 [(2,t66296),(3,t66297),(6,t66298),(9,t66299)])
theorem t35571_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,0,7,3,0,2] [] [] t35571 = true := by
  dsimp only [t35571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66295_ok,t66296_ok,t66297_ok,t66298_ok,t66299_ok]
  decide +kernel
def t35570 : CertTree := (.branch false t66290 [(2,t66291),(5,t66292),(6,t66293),(9,t66294)])
theorem t35570_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,0,7,3,0,2] [] [] t35570 = true := by
  dsimp only [t35570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66290_ok,t66291_ok,t66292_ok,t66293_ok,t66294_ok]
  decide +kernel
def t35569 : CertTree := (.branch false t66285 [(3,t66286),(5,t66287),(6,t66288),(9,t66289)])
theorem t35569_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,0,7,3,0,2] [] [] t35569 = true := by
  dsimp only [t35569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66285_ok,t66286_ok,t66287_ok,t66288_ok,t66289_ok]
  decide +kernel
def t35568 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t35568_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,7,3,0,2] [8] [] t35568 = true := by
  decide +kernel
def t35567 : CertTree := (.branch false t66280 [(2,t66281),(3,t66282),(5,t66283),(7,t66284)])
theorem t35567_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,0,3,8,2] [] [] t35567 = true := by
  dsimp only [t35567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66280_ok,t66281_ok,t66282_ok,t66283_ok,t66284_ok]
  decide +kernel
def t35566 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35566_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,8,3,0,2] [] [] t35566 = true := by
  decide +kernel
def t35565 : CertTree := (.branch false t66275 [(2,t66276),(3,t66277),(7,t66278),(9,t66279)])
theorem t35565_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,7,0,3,0,2] [] [] t35565 = true := by
  dsimp only [t35565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66275_ok,t66276_ok,t66277_ok,t66278_ok,t66279_ok]
  decide +kernel
def t35564 : CertTree := (.branch false t66270 [(2,t66271),(5,t66272),(7,t66273),(9,t66274)])
theorem t35564_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,7,0,3,0,2] [] [] t35564 = true := by
  dsimp only [t35564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66270_ok,t66271_ok,t66272_ok,t66273_ok,t66274_ok]
  decide +kernel
def t35563 : CertTree := (.branch false t66265 [(3,t66266),(5,t66267),(7,t66268),(9,t66269)])
theorem t35563_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,7,0,3,0,2] [] [] t35563 = true := by
  dsimp only [t35563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66265_ok,t66266_ok,t66267_ok,t66268_ok,t66269_ok]
  decide +kernel
def t35562 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t35562_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,0,3,0,2] [8] [] t35562 = true := by
  decide +kernel
def t35561 : CertTree := (.conflictDup 4 6 8 11)
theorem t35561_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,0,3,8,2] [] [] t35561 = true := by
  decide +kernel
def t35560 : CertTree := (.branch false t66260 [(2,t66261),(3,t66262),(6,t66263),(9,t66264)])
theorem t35560_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,8,3,0,2] [] [] t35560 = true := by
  dsimp only [t35560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66260_ok,t66261_ok,t66262_ok,t66263_ok,t66264_ok]
  decide +kernel
def t35559 : CertTree := (.branch false t66255 [(2,t66256),(3,t66257),(7,t66258),(9,t66259)])
theorem t35559_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,8,0,3,0,2] [] [] t35559 = true := by
  dsimp only [t35559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66255_ok,t66256_ok,t66257_ok,t66258_ok,t66259_ok]
  decide +kernel
def t35558 : CertTree := (.branch false t66250 [(2,t66251),(6,t66252),(7,t66253),(9,t66254)])
theorem t35558_ok : checkTreeNode 12 85 9 [1,4,0,8,6,7,0,0,3,0,2] [] [] t35558 = true := by
  dsimp only [t35558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66250_ok,t66251_ok,t66252_ok,t66253_ok,t66254_ok]
  decide +kernel
def t35557 : CertTree := (.conflictDup 0 3 4 6)
theorem t35557_ok : checkTreeNode 12 85 9 [1,4,8,0,6,7,0,0,3,0,2] [] [] t35557 = true := by
  decide +kernel
def t35556 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t35556_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,0,3,0,2] [8] [] t35556 = true := by
  decide +kernel
def t35555 : CertTree := (.conflictDup 3 5 8 11)
theorem t35555_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,0,3,8,2] [] [] t35555 = true := by
  decide +kernel
def t35554 : CertTree := (.branch false t66245 [(2,t66246),(5,t66247),(6,t66248),(9,t66249)])
theorem t35554_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,8,3,0,2] [] [] t35554 = true := by
  dsimp only [t35554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66245_ok,t66246_ok,t66247_ok,t66248_ok,t66249_ok]
  decide +kernel
def t35553 : CertTree := (.branch false t66240 [(2,t66241),(5,t66242),(7,t66243),(9,t66244)])
theorem t35553_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,8,0,3,0,2] [] [] t35553 = true := by
  dsimp only [t35553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66240_ok,t66241_ok,t66242_ok,t66243_ok,t66244_ok]
  decide +kernel
def t35552 : CertTree := (.branch false t66235 [(2,t66236),(6,t66237),(7,t66238),(9,t66239)])
theorem t35552_ok : checkTreeNode 12 85 9 [1,4,0,7,6,8,0,0,3,0,2] [] [] t35552 = true := by
  dsimp only [t35552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66235_ok,t66236_ok,t66237_ok,t66238_ok,t66239_ok]
  decide +kernel
def t35551 : CertTree := (.conflictDup 0 3 3 5)
theorem t35551_ok : checkTreeNode 12 85 9 [1,4,8,7,6,0,0,0,3,0,2] [] [] t35551 = true := by
  decide +kernel
def t35550 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t35550_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,0,3,0,2] [8] [] t35550 = true := by
  decide +kernel
def t35549 : CertTree := (.conflictDup 1 3 8 10)
theorem t35549_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,0,3,8,2] [] [] t35549 = true := by
  decide +kernel
def t35548 : CertTree := (.conflictDup 1 3 7 9)
theorem t35548_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,8,3,0,2] [] [] t35548 = true := by
  decide +kernel
def t35547 : CertTree := (.branch false t66230 [(3,t66231),(5,t66232),(7,t66233),(9,t66234)])
theorem t35547_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,8,0,3,0,2] [] [] t35547 = true := by
  dsimp only [t35547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66230_ok,t66231_ok,t66232_ok,t66233_ok,t66234_ok]
  decide +kernel
def t35546 : CertTree := (.branch false t66225 [(3,t66226),(6,t66227),(7,t66228),(9,t66229)])
theorem t35546_ok : checkTreeNode 12 85 9 [1,4,7,0,6,8,0,0,3,0,2] [] [] t35546 = true := by
  dsimp only [t35546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66225_ok,t66226_ok,t66227_ok,t66228_ok,t66229_ok]
  decide +kernel
def t35545 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t35545_ok : checkTreeNode 12 85 9 [1,4,7,8,6,0,0,0,3,0,2] [] [] t35545 = true := by
  decide +kernel
def t35544 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t35544_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,0,3,0,2] [8] [] t35544 = true := by
  decide +kernel
def t17981 : CertTree := (.branch false t35574 [(2,t35575),(3,t35576),(5,t35577),(6,t35578),(7,t35579)])
theorem t17981_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,0,3,7,2] [] [] t17981 = true := by
  dsimp only [t17981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35574_ok,t35575_ok,t35576_ok,t35577_ok,t35578_ok,t35579_ok]
  decide +kernel
def t17980 : CertTree := (.branch false t35568 [(2,t35569),(3,t35570),(5,t35571),(6,t35572),(9,t35573)])
theorem t17980_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,7,3,0,2] [] [] t17980 = true := by
  dsimp only [t17980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35568_ok,t35569_ok,t35570_ok,t35571_ok,t35572_ok,t35573_ok]
  decide +kernel
def t17979 : CertTree := (.branch false t35562 [(2,t35563),(3,t35564),(5,t35565),(7,t35566),(9,t35567)])
theorem t17979_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,7,0,3,0,2] [] [] t17979 = true := by
  dsimp only [t17979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35562_ok,t35563_ok,t35564_ok,t35565_ok,t35566_ok,t35567_ok]
  decide +kernel
def t17978 : CertTree := (.branch false t35556 [(2,t35557),(3,t35558),(6,t35559),(7,t35560),(9,t35561)])
theorem t17978_ok : checkTreeNode 12 85 8 [1,4,0,0,6,7,0,0,3,0,2] [] [] t17978 = true := by
  dsimp only [t17978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35556_ok,t35557_ok,t35558_ok,t35559_ok,t35560_ok,t35561_ok]
  decide +kernel
def t17977 : CertTree := (.branch false t35550 [(2,t35551),(5,t35552),(6,t35553),(7,t35554),(9,t35555)])
theorem t17977_ok : checkTreeNode 12 85 8 [1,4,0,7,6,0,0,0,3,0,2] [] [] t17977 = true := by
  dsimp only [t17977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35550_ok,t35551_ok,t35552_ok,t35553_ok,t35554_ok,t35555_ok]
  decide +kernel
def t17976 : CertTree := (.branch false t35544 [(3,t35545),(5,t35546),(6,t35547),(7,t35548),(9,t35549)])
theorem t17976_ok : checkTreeNode 12 85 8 [1,4,7,0,6,0,0,0,3,0,2] [] [] t17976 = true := by
  dsimp only [t17976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35544_ok,t35545_ok,t35546_ok,t35547_ok,t35548_ok,t35549_ok]
  decide +kernel
def t17975 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t17975_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,0,3,0,2] [7] [] t17975 = true := by
  decide +kernel
def t8419 : CertTree := (.branch false t17975 [(2,t17976),(3,t17977),(5,t17978),(6,t17979),(7,t17980),(9,t17981)])
theorem t8419_ok : checkTreeNode 12 85 7 [1,4,0,0,6,0,0,0,3,0,2] [] [] t8419 = true := by
  dsimp only [t8419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17975_ok,t17976_ok,t17977_ok,t17978_ok,t17979_ok,t17980_ok,t17981_ok]
  decide +kernel
end Pure12L85
