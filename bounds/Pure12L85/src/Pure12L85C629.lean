import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t147258 : CertTree := (.conflictDup 6 8 8 10)
theorem t147258_ok : checkTreeNode 12 85 12 [2,1,0,9,0,6,4,11,8,7,5] [] [] t147258 = true := by
  decide +kernel
def t147257 : CertTree := (.conflictDup 3 5 8 11)
theorem t147257_ok : checkTreeNode 12 85 12 [2,1,0,9,11,6,4,0,8,7,5] [] [] t147257 = true := by
  decide +kernel
def t147256 : CertTree := (.conflictDup 1 3 9 11)
theorem t147256_ok : checkTreeNode 12 85 12 [2,1,11,9,0,6,4,0,8,7,5] [] [] t147256 = true := by
  decide +kernel
def t147255 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147255_ok : checkTreeNode 12 85 12 [2,1,0,9,0,6,4,0,8,7,5] [11] [] t147255 = true := by
  decide +kernel
def t147254 : CertTree := (.conflictDup 5 8 8 11)
theorem t147254_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,4,11,9,7,5] [] [] t147254 = true := by
  decide +kernel
def t147253 : CertTree := (.conflictDup 4 7 8 11)
theorem t147253_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,4,0,9,7,5] [] [] t147253 = true := by
  decide +kernel
def t147252 : CertTree := (.conflictDup 1 3 9 11)
theorem t147252_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,4,0,9,7,5] [] [] t147252 = true := by
  decide +kernel
def t147251 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147251_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,4,0,9,7,5] [11] [] t147251 = true := by
  decide +kernel
def t147250 : CertTree := (.conflictDup 6 8 8 10)
theorem t147250_ok : checkTreeNode 12 85 12 [2,1,0,9,0,6,4,11,7,8,5] [] [] t147250 = true := by
  decide +kernel
def t147249 : CertTree := (.conflictDup 3 5 8 11)
theorem t147249_ok : checkTreeNode 12 85 12 [2,1,0,9,11,6,4,0,7,8,5] [] [] t147249 = true := by
  decide +kernel
def t147248 : CertTree := (.conflictDup 2 4 8 11)
theorem t147248_ok : checkTreeNode 12 85 12 [2,1,11,9,0,6,4,0,7,8,5] [] [] t147248 = true := by
  decide +kernel
def t147247 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147247_ok : checkTreeNode 12 85 12 [2,1,0,9,0,6,4,0,7,8,5] [11] [] t147247 = true := by
  decide +kernel
def t147246 : CertTree := (.conflictDup 6 8 8 10)
theorem t147246_ok : checkTreeNode 12 85 12 [2,1,0,6,10,9,4,11,8,7,5] [] [] t147246 = true := by
  decide +kernel
def t147245 : CertTree := (.conflictDup 1 3 9 11)
theorem t147245_ok : checkTreeNode 12 85 12 [2,1,11,6,10,9,4,0,8,7,5] [] [] t147245 = true := by
  decide +kernel
def t147244 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t147244_ok : checkTreeNode 12 85 12 [2,1,0,6,10,9,4,0,8,7,5] [11] [] t147244 = true := by
  decide +kernel
def t107710 : CertTree := (.branch false t147255 [(2,t147256),(4,t147257),(7,t147258)])
theorem t107710_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,4,0,8,7,5] [] [] t107710 = true := by
  dsimp only [t107710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147255_ok,t147256_ok,t147257_ok,t147258_ok]
  decide +kernel
def t107709 : CertTree := (.branch false t147251 [(2,t147252),(4,t147253),(7,t147254)])
theorem t107709_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,4,0,9,7,5] [] [] t107709 = true := by
  dsimp only [t107709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147251_ok,t147252_ok,t147253_ok,t147254_ok]
  decide +kernel
def t107708 : CertTree := (.branch false t147247 [(2,t147248),(4,t147249),(7,t147250)])
theorem t107708_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,4,0,7,8,5] [] [] t107708 = true := by
  dsimp only [t107708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147247_ok,t147248_ok,t147249_ok,t147250_ok]
  decide +kernel
def t107707 : CertTree := (.conflictDup 3 5 6 8)
theorem t107707_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,4,10,9,7,5] [] [] t107707 = true := by
  decide +kernel
def t107706 : CertTree := (.conflictDup 4 6 8 10)
theorem t107706_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,4,0,9,7,5] [] [] t107706 = true := by
  decide +kernel
def t107705 : CertTree := (.conflictDup 0 4 8 11)
theorem t107705_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,4,0,9,7,5] [] [] t107705 = true := by
  decide +kernel
def t107704 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107704_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,4,0,9,7,5] [10] [] t107704 = true := by
  decide +kernel
def t107703 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t107703_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,4,10,8,7,5] [] [] t107703 = true := by
  decide +kernel
def t107702 : CertTree := (.branch false t147244 [(2,t147245),(7,t147246)])
theorem t107702_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,4,0,8,7,5] [] [] t107702 = true := by
  dsimp only [t107702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147244_ok,t147245_ok,t147246_ok]
  decide +kernel
def t107701 : CertTree := (.conflictDup 0 3 5 7)
theorem t107701_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,4,0,8,7,5] [] [] t107701 = true := by
  decide +kernel
def t107700 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107700_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,4,0,8,7,5] [10] [] t107700 = true := by
  decide +kernel
def t107699 : CertTree := (.conflictDup 3 5 6 8)
theorem t107699_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,4,10,9,7,5] [] [] t107699 = true := by
  decide +kernel
def t107698 : CertTree := (.conflictDup 3 5 5 7)
theorem t107698_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,4,0,9,7,5] [] [] t107698 = true := by
  decide +kernel
def t107697 : CertTree := (.conflictDup 2 4 8 10)
theorem t107697_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,4,0,9,7,5] [] [] t107697 = true := by
  decide +kernel
def t107696 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107696_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,4,0,9,7,5] [10] [] t107696 = true := by
  decide +kernel
def t69725 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t69725_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,4,9,8,7,5] [] [] t69725 = true := by
  decide +kernel
def t69724 : CertTree := (.conflictDup 4 6 8 10)
theorem t69724_ok : checkTreeNode 12 85 10 [2,1,0,0,9,6,4,0,8,7,5] [] [] t69724 = true := by
  decide +kernel
def t69723 : CertTree := (.advance 5 7 t107710)
theorem t69723_ok : checkTreeNode 12 85 10 [2,1,0,9,0,6,4,0,8,7,5] [] [] t69723 = true := by
  dsimp only [t69723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107710_ok]
  decide +kernel
def t69722 : CertTree := (.conflictDup 0 3 9 11)
theorem t69722_ok : checkTreeNode 12 85 10 [2,1,9,0,0,6,4,0,8,7,5] [] [] t69722 = true := by
  decide +kernel
def t69721 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t69721_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,4,0,8,7,5] [9] [] t69721 = true := by
  decide +kernel
def t69720 : CertTree := (.advance 5 7 t107709)
theorem t69720_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,4,0,9,7,5] [] [] t69720 = true := by
  dsimp only [t69720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107709_ok]
  decide +kernel
def t69719 : CertTree := (.dual 5000 [(139,p 0x5cb4a05a4e2d262641483c718830c2),(46,p 0x5cb4a0524e252622394824418820c2),(463,p 0x2e525025271e314824418820c2)] [])
theorem t69719_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,4,9,0,7,5] [] [] t69719 = true := by
  decide +kernel
def t69718 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t69718_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,4,0,0,7,5] [] [] t69718 = true := by
  decide +kernel
def t69717 : CertTree := (.conflictDup 0 3 9 11)
theorem t69717_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,4,0,0,7,5] [] [] t69717 = true := by
  decide +kernel
def t69716 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69716_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,4,0,0,7,5] [9] [] t69716 = true := by
  decide +kernel
def t69715 : CertTree := (.conflictDup 6 8 9 11)
theorem t69715_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,4,9,7,8,5] [] [] t69715 = true := by
  decide +kernel
def t69714 : CertTree := (.conflictDup 4 6 8 10)
theorem t69714_ok : checkTreeNode 12 85 10 [2,1,0,0,9,6,4,0,7,8,5] [] [] t69714 = true := by
  decide +kernel
def t69713 : CertTree := (.advance 5 7 t107708)
theorem t69713_ok : checkTreeNode 12 85 10 [2,1,0,9,0,6,4,0,7,8,5] [] [] t69713 = true := by
  dsimp only [t69713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107708_ok]
  decide +kernel
def t69712 : CertTree := (.conflictDup 1 3 5 7)
theorem t69712_ok : checkTreeNode 12 85 10 [2,1,9,0,0,6,4,0,7,8,5] [] [] t69712 = true := by
  decide +kernel
def t69711 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t69711_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,4,0,7,8,5] [9] [] t69711 = true := by
  decide +kernel
def t69710 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t69710_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,4,9,8,7,5] [] [] t69710 = true := by
  decide +kernel
def t69709 : CertTree := (.conflictDup 4 6 8 10)
theorem t69709_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,4,0,8,7,5] [] [] t69709 = true := by
  decide +kernel
def t69708 : CertTree := (.conflictDup 3 5 8 10)
theorem t69708_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,4,0,8,7,5] [] [] t69708 = true := by
  decide +kernel
def t69707 : CertTree := (.conflictDup 0 3 9 11)
theorem t69707_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,4,0,8,7,5] [] [] t69707 = true := by
  decide +kernel
def t69706 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69706_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,4,0,8,7,5] [9] [] t69706 = true := by
  decide +kernel
def t69705 : CertTree := (.branch false t107704 [(2,t107705),(5,t107706),(7,t107707)])
theorem t69705_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,4,0,9,7,5] [] [] t69705 = true := by
  dsimp only [t69705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107704_ok,t107705_ok,t107706_ok,t107707_ok]
  decide +kernel
def t69704 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69704_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,4,9,0,7,5] [] [] t69704 = true := by
  decide +kernel
def t69703 : CertTree := (.dual 25 [(1,p 0x5d72d0714830941442083c718838c2),(1,p 0x2eb968389418420a34518828c2)] [])
theorem t69703_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,4,0,0,7,5] [] [] t69703 = true := by
  decide +kernel
def t69702 : CertTree := (.conflictDup 0 3 9 11)
theorem t69702_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,4,0,0,7,5] [] [] t69702 = true := by
  decide +kernel
def t69701 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t69701_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,4,0,0,7,5] [9] [] t69701 = true := by
  decide +kernel
def t69700 : CertTree := (.conflictDup 6 8 9 11)
theorem t69700_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,4,9,7,8,5] [] [] t69700 = true := by
  decide +kernel
def t69699 : CertTree := (.conflictDup 5 7 9 11)
theorem t69699_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,4,0,7,8,5] [] [] t69699 = true := by
  decide +kernel
def t69698 : CertTree := (.conflictDup 3 5 8 10)
theorem t69698_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,4,0,7,8,5] [] [] t69698 = true := by
  decide +kernel
def t69697 : CertTree := (.dual 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] [])
theorem t69697_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,4,0,7,8,5] [] [] t69697 = true := by
  decide +kernel
def t69696 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69696_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,4,0,7,8,5] [9] [] t69696 = true := by
  decide +kernel
def t69695 : CertTree := (.dual 10002 [(680,p 0x9a2394834518828c2),(194,p 0x9a239482c418820c2),(97,p 0x99a29482c418820c2),(194,p 0x99a294824418820c2)] [])
theorem t69695_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,4,9,8,7,5] [] [] t69695 = true := by
  decide +kernel
def t69694 : CertTree := (.branch false t107700 [(2,t107701),(4,t107702),(7,t107703)])
theorem t69694_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,4,0,8,7,5] [] [] t69694 = true := by
  dsimp only [t69694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107700_ok,t107701_ok,t107702_ok,t107703_ok]
  decide +kernel
def t69693 : CertTree := (.conflictDup 3 5 8 10)
theorem t69693_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,4,0,8,7,5] [] [] t69693 = true := by
  decide +kernel
def t69692 : CertTree := (.conflictDup 0 3 9 11)
theorem t69692_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,4,0,8,7,5] [] [] t69692 = true := by
  decide +kernel
def t69691 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69691_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,4,0,8,7,5] [9] [] t69691 = true := by
  decide +kernel
def t69690 : CertTree := (.branch false t107696 [(2,t107697),(5,t107698),(7,t107699)])
theorem t69690_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,4,0,9,7,5] [] [] t69690 = true := by
  dsimp only [t69690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107696_ok,t107697_ok,t107698_ok,t107699_ok]
  decide +kernel
def t69689 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69689_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,4,9,0,7,5] [] [] t69689 = true := by
  decide +kernel
def t69688 : CertTree := (.dual 9999 [(833,p 0x2eb948389418420a2c518828c2),(278,p 0x1754941c420c2c518828c2)] [])
theorem t69688_ok : checkTreeNode 12 85 10 [2,1,0,6,8,9,4,0,0,7,5] [] [] t69688 = true := by
  decide +kernel
def t69687 : CertTree := (.conflictDup 0 3 9 11)
theorem t69687_ok : checkTreeNode 12 85 10 [2,1,9,6,8,0,4,0,0,7,5] [] [] t69687 = true := by
  decide +kernel
def t69686 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t69686_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,4,0,0,7,5] [9] [] t69686 = true := by
  decide +kernel
def t69685 : CertTree := (.conflictDup 6 8 9 11)
theorem t69685_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,4,9,7,8,5] [] [] t69685 = true := by
  decide +kernel
def t69684 : CertTree := (.conflictDup 5 7 9 11)
theorem t69684_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,4,0,7,8,5] [] [] t69684 = true := by
  decide +kernel
def t69683 : CertTree := (.conflictDup 3 5 8 10)
theorem t69683_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,4,0,7,8,5] [] [] t69683 = true := by
  decide +kernel
def t69682 : CertTree := (.conflictDup 2 4 8 10)
theorem t69682_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,4,0,7,8,5] [] [] t69682 = true := by
  decide +kernel
def t69681 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69681_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,4,0,7,8,5] [9] [] t69681 = true := by
  decide +kernel
def t37359 : CertTree := (.branch false t69721 [(2,t69722),(3,t69723),(4,t69724),(7,t69725)])
theorem t37359_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,4,0,8,7,5] [] [] t37359 = true := by
  dsimp only [t37359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69721_ok,t69722_ok,t69723_ok,t69724_ok,t69725_ok]
  decide +kernel
def t37358 : CertTree := (.conflictDup 6 8 9 11)
theorem t37358_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,4,8,0,7,5] [] [] t37358 = true := by
  decide +kernel
def t37357 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061482913c718838c2),(416,p 0x5d3210710830d1c318818c2),(834,p 0x2e890838b1c318818c2)] [])
theorem t37357_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,4,0,0,7,5] [] [] t37357 = true := by
  decide +kernel
def t37356 : CertTree := (.branch false t69716 [(2,t69717),(4,t69718),(7,t69719),(8,t69720)])
theorem t37356_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,4,0,0,7,5] [] [] t37356 = true := by
  dsimp only [t37356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69716_ok,t69717_ok,t69718_ok,t69719_ok,t69720_ok]
  decide +kernel
def t37355 : CertTree := (.dual 10001 [(1667,p 0xaa6420e2106162108),(3333,p 0x132108162108),(1667,p 0x2529162108),(3333,p 0x162108)] [])
theorem t37355_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,4,0,0,7,5] [] [] t37355 = true := by
  decide +kernel
def t37354 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t37354_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,4,0,0,7,5] [8] [] t37354 = true := by
  decide +kernel
def t37353 : CertTree := (.branch false t69711 [(2,t69712),(3,t69713),(4,t69714),(7,t69715)])
theorem t37353_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,4,0,7,8,5] [] [] t37353 = true := by
  dsimp only [t37353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69711_ok,t69712_ok,t69713_ok,t69714_ok,t69715_ok]
  decide +kernel
def t37352 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t37352_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,4,8,7,0,5] [] [] t37352 = true := by
  decide +kernel
def t37351 : CertTree := (.dual 10003 [(115,p 0x172d492e5a0e2d061682933c718838c2),(345,p 0x172d492e5a0e29061282913c718838c2),(1034,p 0x5cb524990838b1c318818c2)] [])
theorem t37351_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,4,0,7,0,5] [] [] t37351 = true := by
  decide +kernel
def t37350 : CertTree := (.dual 10002 [(1667,p 0x172d49264a0e25061e394824418820c2),(3333,p 0x5294)] [])
theorem t37350_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,4,0,7,0,5] [] [] t37350 = true := by
  decide +kernel
def t37349 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t37349_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,4,0,7,0,5] [] [] t37349 = true := by
  decide +kernel
def t37348 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t37348_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,4,0,7,0,5] [8] [] t37348 = true := by
  decide +kernel
def t37347 : CertTree := (.branch false t69706 [(2,t69707),(3,t69708),(5,t69709),(7,t69710)])
theorem t37347_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,4,0,8,7,5] [] [] t37347 = true := by
  dsimp only [t37347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69706_ok,t69707_ok,t69708_ok,t69709_ok,t69710_ok]
  decide +kernel
def t37346 : CertTree := (.conflictDup 6 8 9 11)
theorem t37346_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,4,8,0,7,5] [] [] t37346 = true := by
  decide +kernel
def t37345 : CertTree := (.conflictDup 5 7 9 11)
theorem t37345_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,4,0,0,7,5] [] [] t37345 = true := by
  decide +kernel
def t37344 : CertTree := (.branch false t69701 [(2,t69702),(5,t69703),(7,t69704),(8,t69705)])
theorem t37344_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,4,0,0,7,5] [] [] t37344 = true := by
  dsimp only [t37344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69701_ok,t69702_ok,t69703_ok,t69704_ok,t69705_ok]
  decide +kernel
def t37343 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t37343_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,4,0,0,7,5] [] [] t37343 = true := by
  decide +kernel
def t37342 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37342_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,4,0,0,7,5] [8] [] t37342 = true := by
  decide +kernel
def t37341 : CertTree := (.branch false t69696 [(2,t69697),(3,t69698),(5,t69699),(7,t69700)])
theorem t37341_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,4,0,7,8,5] [] [] t37341 = true := by
  dsimp only [t37341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69696_ok,t69697_ok,t69698_ok,t69699_ok,t69700_ok]
  decide +kernel
def t37340 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cb92629134518828c2),(131,p 0x172d4916a40b51c992628f34518828c2),(307,p 0x172d4916a40b51c990628f34518828c2),(88,p 0x172d4916a40b51c990628f2c418820c2),(132,p 0x172d4916a40b51c990628d2c418820c2),(350,p 0x172d4916a40b51c88e628b2c418820c2),(132,p 0x172d4916a40b51c88e628b24318818c2)] [])
theorem t37340_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,4,8,7,0,5] [] [] t37340 = true := by
  decide +kernel
def t37339 : CertTree := (.dual 10003 [(115,p 0x172d492e5a0e2d061682933c718838c2),(345,p 0x172d492e5a0e29061282913c718838c2),(1034,p 0x5cb524990838b1c318818c2)] [])
theorem t37339_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,4,0,7,0,5] [] [] t37339 = true := by
  decide +kernel
def t37338 : CertTree := (.dual 5000 [(60,p 0x172d492e5a0e54931441883c718838c2),(329,p 0x172d492e5a0e4c8314398834518828c2),(90,p 0x172d492a4a0e44731439882c518828c2)] [])
theorem t37338_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,4,0,7,0,5] [] [] t37338 = true := by
  decide +kernel
def t37337 : CertTree := (.dual 16 [(3,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c73142108)] [])
theorem t37337_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,4,0,7,0,5] [] [] t37337 = true := by
  decide +kernel
def t37336 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t37336_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,4,0,7,0,5] [8] [] t37336 = true := by
  decide +kernel
def t37335 : CertTree := (.branch false t69691 [(2,t69692),(4,t69693),(5,t69694),(7,t69695)])
theorem t37335_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,4,0,8,7,5] [] [] t37335 = true := by
  dsimp only [t37335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69691_ok,t69692_ok,t69693_ok,t69694_ok,t69695_ok]
  decide +kernel
def t37334 : CertTree := (.conflictDup 6 8 9 11)
theorem t37334_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,4,8,0,7,5] [] [] t37334 = true := by
  decide +kernel
def t37333 : CertTree := (.conflictDup 5 7 9 11)
theorem t37333_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,4,0,0,7,5] [] [] t37333 = true := by
  decide +kernel
def t37332 : CertTree := (.branch false t69686 [(2,t69687),(5,t69688),(7,t69689),(8,t69690)])
theorem t37332_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,4,0,0,7,5] [] [] t37332 = true := by
  dsimp only [t37332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69686_ok,t69687_ok,t69688_ok,t69689_ok,t69690_ok]
  decide +kernel
def t37331 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t37331_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,4,0,0,7,5] [] [] t37331 = true := by
  decide +kernel
def t37330 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37330_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,4,0,0,7,5] [8] [] t37330 = true := by
  decide +kernel
def t37329 : CertTree := (.branch false t69681 [(2,t69682),(4,t69683),(5,t69684),(7,t69685)])
theorem t37329_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,4,0,7,8,5] [] [] t37329 = true := by
  dsimp only [t37329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69681_ok,t69682_ok,t69683_ok,t69684_ok,t69685_ok]
  decide +kernel
def t37328 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cba6414834518828c2),(131,p 0x172d4916a40b51c9a6394834518828c2),(307,p 0x172d4916a40b51c9a2394834518828c2),(88,p 0x172d4916a40b51c9a239482c418820c2),(132,p 0x172d4916a40b51c9a231482c418820c2),(350,p 0x172d4916a40b51c89e29482c418820c2),(132,p 0x172d4916a40b51c89e294824318818c2)] [])
theorem t37328_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,4,8,7,0,5] [] [] t37328 = true := by
  decide +kernel
def t37327 : CertTree := (.dual 9 [(1,p 0x172d492e520e25061e39482c518828c2)] [])
theorem t37327_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,4,0,7,0,5] [] [] t37327 = true := by
  decide +kernel
def t37326 : CertTree := (.dual 10003 [(769,p 0x172d492e5a0e4c8314398834518828c2),(257,p 0x172d492a4a0e44731439882c518828c2),(512,p 0xa528318c)] [])
theorem t37326_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,4,0,7,0,5] [] [] t37326 = true := by
  decide +kernel
def t37325 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t37325_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,4,0,7,0,5] [] [] t37325 = true := by
  decide +kernel
def t37324 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t37324_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,4,0,7,0,5] [8] [] t37324 = true := by
  decide +kernel
def t18804 : CertTree := (.branch false t37354 [(2,t37355),(3,t37356),(4,t37357),(7,t37358),(8,t37359)])
theorem t18804_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,4,0,0,7,5] [] [] t18804 = true := by
  dsimp only [t18804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37354_ok,t37355_ok,t37356_ok,t37357_ok,t37358_ok,t37359_ok]
  decide +kernel
def t18803 : CertTree := (.branch false t37348 [(2,t37349),(3,t37350),(4,t37351),(7,t37352),(9,t37353)])
theorem t18803_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,4,0,7,0,5] [] [] t18803 = true := by
  dsimp only [t18803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37348_ok,t37349_ok,t37350_ok,t37351_ok,t37352_ok,t37353_ok]
  decide +kernel
def t18802 : CertTree := (.dual 9996 [(370,p 0x2eb96940b49c5a4c4d134618830c2),(741,p 0x175ca4a04a4e3cd24418820c2),(370,p 0xba64a503491c318818c2)] [])
theorem t18802_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,4,7,0,0,5] [] [] t18802 = true := by
  decide +kernel
def t18801 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t18801_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,4,0,0,0,5] [] [] t18801 = true := by
  decide +kernel
def t18800 : CertTree := (.dual 10000 [(250,p 0x2ebae5a0e2d062641483c718830c2),(167,p 0x2ebae520e250622394824418820c2),(916,p 0x2eba64a0e21061e314824418820c2),(667,p 0x2a4a52)] [])
theorem t18800_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,4,0,0,0,5] [] [] t18800 = true := by
  decide +kernel
def t18799 : CertTree := (.conflictDup 0 3 5 7)
theorem t18799_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,4,0,0,0,5] [] [] t18799 = true := by
  decide +kernel
def t18798 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t18798_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,4,0,0,0,5] [7] [] t18798 = true := by
  decide +kernel
def t18797 : CertTree := (.branch false t37342 [(2,t37343),(3,t37344),(5,t37345),(7,t37346),(8,t37347)])
theorem t18797_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,4,0,0,7,5] [] [] t18797 = true := by
  dsimp only [t18797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37342_ok,t37343_ok,t37344_ok,t37345_ok,t37346_ok,t37347_ok]
  decide +kernel
def t18796 : CertTree := (.branch false t37336 [(2,t37337),(3,t37338),(5,t37339),(7,t37340),(9,t37341)])
theorem t18796_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,4,0,7,0,5] [] [] t18796 = true := by
  dsimp only [t18796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37336_ok,t37337_ok,t37338_ok,t37339_ok,t37340_ok,t37341_ok]
  decide +kernel
def t18795 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t18795_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,4,7,0,0,5] [] [] t18795 = true := by
  decide +kernel
def t18794 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t18794_ok : checkTreeNode 12 85 8 [2,1,0,0,6,7,4,0,0,0,5] [] [] t18794 = true := by
  decide +kernel
def t18793 : CertTree := (.dual 10003 [(769,p 0x2ebae5a0e4c8314398834518828c2),(257,p 0x2ebaa4a0e44731439882c518828c2),(512,p 0x5494a4318c)] [])
theorem t18793_ok : checkTreeNode 12 85 8 [2,1,0,7,6,0,4,0,0,0,5] [] [] t18793 = true := by
  decide +kernel
def t18792 : CertTree := (.dual 8 [(1,p 0x2ebaa4a0e44731458a41852082102),(1,p 0x2e9a2420e3c63142108),(1,p 0x2a4a52)] [])
theorem t18792_ok : checkTreeNode 12 85 8 [2,1,7,0,6,0,4,0,0,0,5] [] [] t18792 = true := by
  decide +kernel
def t18791 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t18791_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,4,0,0,0,5] [7] [] t18791 = true := by
  decide +kernel
def t18790 : CertTree := (.branch false t37330 [(2,t37331),(4,t37332),(5,t37333),(7,t37334),(8,t37335)])
theorem t18790_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,4,0,0,7,5] [] [] t18790 = true := by
  dsimp only [t18790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37330_ok,t37331_ok,t37332_ok,t37333_ok,t37334_ok,t37335_ok]
  decide +kernel
def t18789 : CertTree := (.branch false t37324 [(2,t37325),(4,t37326),(5,t37327),(7,t37328),(9,t37329)])
theorem t18789_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,4,0,7,0,5] [] [] t18789 = true := by
  dsimp only [t18789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37324_ok,t37325_ok,t37326_ok,t37327_ok,t37328_ok,t37329_ok]
  decide +kernel
def t18788 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb94940949c89e314824418820c2)] [])
theorem t18788_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,4,7,0,0,5] [] [] t18788 = true := by
  decide +kernel
def t18787 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t18787_ok : checkTreeNode 12 85 8 [2,1,0,6,0,7,4,0,0,0,5] [] [] t18787 = true := by
  decide +kernel
def t18786 : CertTree := (.dual 10003 [(769,p 0x2ebae5a0e4c8314398834518828c2),(257,p 0x2ebaa4a0e44731439882c518828c2),(512,p 0x5494a4318c)] [])
theorem t18786_ok : checkTreeNode 12 85 8 [2,1,0,6,7,0,4,0,0,0,5] [] [] t18786 = true := by
  decide +kernel
def t18785 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t18785_ok : checkTreeNode 12 85 8 [2,1,7,6,0,0,4,0,0,0,5] [] [] t18785 = true := by
  decide +kernel
def t18784 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t18784_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,4,0,0,0,5] [7] [] t18784 = true := by
  decide +kernel
def t8745 : CertTree := (.dual 10001 [(455,p 0x5d72d2816939544f34518828c2),(454,p 0x5d72d2816939344f2c518828c2),(455,p 0xb92948f2c91c318818c2)] [])
theorem t8745_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,6,0,0,5] [] [] t8745 = true := by
  decide +kernel
def t8744 : CertTree := (.branch false t18798 [(2,t18799),(3,t18800),(4,t18801),(7,t18802),(8,t18803),(9,t18804)])
theorem t8744_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,4,0,0,0,5] [] [] t8744 = true := by
  dsimp only [t8744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18798_ok,t18799_ok,t18800_ok,t18801_ok,t18802_ok,t18803_ok,t18804_ok]
  decide +kernel
def t8743 : CertTree := (.branch false t18791 [(2,t18792),(3,t18793),(5,t18794),(7,t18795),(8,t18796),(9,t18797)])
theorem t8743_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,4,0,0,0,5] [] [] t8743 = true := by
  dsimp only [t8743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18791_ok,t18792_ok,t18793_ok,t18794_ok,t18795_ok,t18796_ok,t18797_ok]
  decide +kernel
def t8742 : CertTree := (.branch false t18784 [(2,t18785),(4,t18786),(5,t18787),(7,t18788),(8,t18789),(9,t18790)])
theorem t8742_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,4,0,0,0,5] [] [] t8742 = true := by
  dsimp only [t8742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18784_ok,t18785_ok,t18786_ok,t18787_ok,t18788_ok,t18789_ok,t18790_ok]
  decide +kernel
end Pure12L85
