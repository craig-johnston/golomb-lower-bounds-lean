import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159134 : CertTree := (.conflictDup 4 6 8 10)
theorem t159134_ok : checkTreeNode 12 85 13 [1,2,0,6,10,9,8,5,12,7,4] [] [] t159134 = true := by
  decide +kernel
def t159133 : CertTree := (.dual 7057 [(588,p 0xb96940949c4a4c),(2353,p 0x4a52)] [])
theorem t159133_ok : checkTreeNode 12 85 13 [1,2,12,6,10,9,8,5,0,7,4] [] [] t159133 = true := by
  decide +kernel
def t159132 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159132_ok : checkTreeNode 12 85 13 [1,2,0,6,10,9,8,5,0,7,4] [12] [] t159132 = true := by
  decide +kernel
def t159131 : CertTree := (.conflictDup 5 8 8 11)
theorem t159131_ok : checkTreeNode 12 85 13 [1,2,0,6,9,10,8,5,12,7,4] [] [] t159131 = true := by
  decide +kernel
def t159130 : CertTree := (.conflictDup 2 4 5 7)
theorem t159130_ok : checkTreeNode 12 85 13 [1,2,12,6,9,10,8,5,0,7,4] [] [] t159130 = true := by
  decide +kernel
def t159129 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159129_ok : checkTreeNode 12 85 13 [1,2,0,6,9,10,8,5,0,7,4] [12] [] t159129 = true := by
  decide +kernel
def t159128 : CertTree := (.conflictDup 3 6 7 10)
theorem t159128_ok : checkTreeNode 12 85 13 [1,2,0,6,10,8,9,5,12,7,4] [] [] t159128 = true := by
  decide +kernel
def t159127 : CertTree := (.conflictDup 1 3 6 8)
theorem t159127_ok : checkTreeNode 12 85 13 [1,2,12,6,10,8,9,5,0,7,4] [] [] t159127 = true := by
  decide +kernel
def t159126 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159126_ok : checkTreeNode 12 85 13 [1,2,0,6,10,8,9,5,0,7,4] [12] [] t159126 = true := by
  decide +kernel
def t159125 : CertTree := (.conflictDup 3 6 8 11)
theorem t159125_ok : checkTreeNode 12 85 13 [1,2,0,6,8,9,10,5,12,7,4] [] [] t159125 = true := by
  decide +kernel
def t159124 : CertTree := (.conflictDup 0 3 6 8)
theorem t159124_ok : checkTreeNode 12 85 13 [1,2,12,6,8,9,10,5,0,7,4] [] [] t159124 = true := by
  decide +kernel
def t159123 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159123_ok : checkTreeNode 12 85 13 [1,2,0,6,8,9,10,5,0,7,4] [12] [] t159123 = true := by
  decide +kernel
def t120136 : CertTree := (.branch false t159132 [(2,t159133),(8,t159134)])
theorem t120136_ok : checkTreeNode 12 85 12 [1,2,0,6,10,9,8,5,0,7,4] [] [] t120136 = true := by
  dsimp only [t120136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159132_ok,t159133_ok,t159134_ok]
  decide +kernel
def t120135 : CertTree := (.branch false t159129 [(2,t159130),(8,t159131)])
theorem t120135_ok : checkTreeNode 12 85 12 [1,2,0,6,9,10,8,5,0,7,4] [] [] t120135 = true := by
  dsimp only [t120135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159129_ok,t159130_ok,t159131_ok]
  decide +kernel
def t120134 : CertTree := (.branch false t159126 [(2,t159127),(8,t159128)])
theorem t120134_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,9,5,0,7,4] [] [] t120134 = true := by
  dsimp only [t120134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159126_ok,t159127_ok,t159128_ok]
  decide +kernel
def t120133 : CertTree := (.branch false t159123 [(2,t159124),(8,t159125)])
theorem t120133_ok : checkTreeNode 12 85 12 [1,2,0,6,8,9,10,5,0,7,4] [] [] t120133 = true := by
  dsimp only [t120133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159123_ok,t159124_ok,t159125_ok]
  decide +kernel
def t120132 : CertTree := (.conflictDup 6 8 8 10)
theorem t120132_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,11,5,7,9,4] [] [] t120132 = true := by
  decide +kernel
def t120131 : CertTree := (.conflictDup 1 3 9 11)
theorem t120131_ok : checkTreeNode 12 85 12 [1,2,11,6,8,10,0,5,7,9,4] [] [] t120131 = true := by
  decide +kernel
def t120130 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120130_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,5,7,9,4] [11] [] t120130 = true := by
  decide +kernel
def t82744 : CertTree := (.conflictDup 5 7 8 11)
theorem t82744_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,10,5,8,7,4] [] [] t82744 = true := by
  decide +kernel
def t82743 : CertTree := (.conflictDup 4 6 8 11)
theorem t82743_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,0,5,8,7,4] [] [] t82743 = true := by
  decide +kernel
def t82742 : CertTree := (.conflictDup 0 4 8 11)
theorem t82742_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,0,5,8,7,4] [] [] t82742 = true := by
  decide +kernel
def t82741 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82741_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,0,5,8,7,4] [10] [] t82741 = true := by
  decide +kernel
def t82740 : CertTree := (.conflictDup 5 7 8 10)
theorem t82740_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,8,5,10,7,4] [] [] t82740 = true := by
  decide +kernel
def t82739 : CertTree := (.advance 9 11 t120136)
theorem t82739_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,8,5,0,7,4] [] [] t82739 = true := by
  dsimp only [t82739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120136_ok]
  decide +kernel
def t82738 : CertTree := (.conflictDup 0 3 6 8)
theorem t82738_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,8,5,0,7,4] [] [] t82738 = true := by
  decide +kernel
def t82737 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82737_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,8,5,0,7,4] [10] [] t82737 = true := by
  decide +kernel
def t82736 : CertTree := (.conflictDup 3 5 7 9)
theorem t82736_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,8,5,10,7,4] [] [] t82736 = true := by
  decide +kernel
def t82735 : CertTree := (.advance 9 11 t120135)
theorem t82735_ok : checkTreeNode 12 85 11 [1,2,0,6,9,10,8,5,0,7,4] [] [] t82735 = true := by
  dsimp only [t82735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120135_ok]
  decide +kernel
def t82734 : CertTree := (.conflictDup 0 3 6 8)
theorem t82734_ok : checkTreeNode 12 85 11 [1,2,10,6,9,0,8,5,0,7,4] [] [] t82734 = true := by
  decide +kernel
def t82733 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t82733_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,8,5,0,7,4] [10] [] t82733 = true := by
  decide +kernel
def t82732 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82732_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,10,5,9,7,4] [] [] t82732 = true := by
  decide +kernel
def t82731 : CertTree := (.conflictDup 3 5 8 10)
theorem t82731_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,0,5,9,7,4] [] [] t82731 = true := by
  decide +kernel
def t82730 : CertTree := (.conflictDup 2 4 8 10)
theorem t82730_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,0,5,9,7,4] [] [] t82730 = true := by
  decide +kernel
def t82729 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82729_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,5,9,7,4] [10] [] t82729 = true := by
  decide +kernel
def t82728 : CertTree := (.conflictDup 5 7 8 10)
theorem t82728_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,9,5,10,7,4] [] [] t82728 = true := by
  decide +kernel
def t82727 : CertTree := (.advance 9 11 t120134)
theorem t82727_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,9,5,0,7,4] [] [] t82727 = true := by
  dsimp only [t82727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120134_ok]
  decide +kernel
def t82726 : CertTree := (.dual 5 [(1,p 0x1729281a3148),(1,p 0x294a)] [])
theorem t82726_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,9,5,0,7,4] [] [] t82726 = true := by
  decide +kernel
def t82725 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82725_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,9,5,0,7,4] [10] [] t82725 = true := by
  decide +kernel
def t82724 : CertTree := (.conflictDup 4 6 8 10)
theorem t82724_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,5,10,7,4] [] [] t82724 = true := by
  decide +kernel
def t82723 : CertTree := (.conflictDup 3 5 6 8)
theorem t82723_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,10,5,0,7,4] [] [] t82723 = true := by
  decide +kernel
def t82722 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t82722_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,0,5,0,7,4] [] [] t82722 = true := by
  decide +kernel
def t82721 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82721_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,5,0,7,4] [10] [] t82721 = true := by
  decide +kernel
def t82720 : CertTree := (.conflictDup 4 6 8 10)
theorem t82720_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,5,10,7,4] [] [] t82720 = true := by
  decide +kernel
def t82719 : CertTree := (.advance 9 11 t120133)
theorem t82719_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,10,5,0,7,4] [] [] t82719 = true := by
  dsimp only [t82719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120133_ok]
  decide +kernel
def t82718 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t82718_ok : checkTreeNode 12 85 11 [1,2,10,6,8,9,0,5,0,7,4] [] [] t82718 = true := by
  decide +kernel
def t82717 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82717_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,5,0,7,4] [10] [] t82717 = true := by
  decide +kernel
def t82716 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82716_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,10,5,7,9,4] [] [] t82716 = true := by
  decide +kernel
def t82715 : CertTree := (.conflictDup 3 5 8 10)
theorem t82715_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,0,5,7,9,4] [] [] t82715 = true := by
  decide +kernel
def t82714 : CertTree := (.conflictDup 0 3 9 11)
theorem t82714_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,0,5,7,9,4] [] [] t82714 = true := by
  decide +kernel
def t82713 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82713_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,5,7,9,4] [10] [] t82713 = true := by
  decide +kernel
def t82712 : CertTree := (.conflictDup 4 6 8 10)
theorem t82712_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,5,7,10,4] [] [] t82712 = true := by
  decide +kernel
def t82711 : CertTree := (.conflictDup 3 5 6 8)
theorem t82711_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,10,5,7,0,4] [] [] t82711 = true := by
  decide +kernel
def t82710 : CertTree := (.conflictDup 1 3 7 9)
theorem t82710_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,0,5,7,0,4] [] [] t82710 = true := by
  decide +kernel
def t82709 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82709_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,5,7,0,4] [10] [] t82709 = true := by
  decide +kernel
def t82708 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82708_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,10,5,7,9,4] [] [] t82708 = true := by
  decide +kernel
def t82707 : CertTree := (.branch false t120130 [(2,t120131),(6,t120132)])
theorem t82707_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,0,5,7,9,4] [] [] t82707 = true := by
  dsimp only [t82707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120130_ok,t120131_ok,t120132_ok]
  decide +kernel
def t82706 : CertTree := (.conflictDup 0 3 9 11)
theorem t82706_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,0,5,7,9,4] [] [] t82706 = true := by
  decide +kernel
def t82705 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t82705_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,5,7,9,4] [10] [] t82705 = true := by
  decide +kernel
def t82704 : CertTree := (.conflictDup 3 5 9 11)
theorem t82704_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,5,7,10,4] [] [] t82704 = true := by
  decide +kernel
def t82703 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t82703_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,10,5,7,0,4] [] [] t82703 = true := by
  decide +kernel
def t82702 : CertTree := (.conflictDup 1 3 7 9)
theorem t82702_ok : checkTreeNode 12 85 11 [1,2,10,6,8,9,0,5,7,0,4] [] [] t82702 = true := by
  decide +kernel
def t82701 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82701_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,5,7,0,4] [10] [] t82701 = true := by
  decide +kernel
def t82700 : CertTree := (.conflictDup 5 7 7 9)
theorem t82700_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,5,10,9,4] [] [] t82700 = true := by
  decide +kernel
def t82699 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t82699_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,7,5,0,9,4] [] [] t82699 = true := by
  decide +kernel
def t82698 : CertTree := (.conflictDup 0 3 9 11)
theorem t82698_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,7,5,0,9,4] [] [] t82698 = true := by
  decide +kernel
def t82697 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82697_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,5,0,9,4] [10] [] t82697 = true := by
  decide +kernel
def t82696 : CertTree := (.conflictDup 5 7 8 10)
theorem t82696_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,10,5,9,8,4] [] [] t82696 = true := by
  decide +kernel
def t82695 : CertTree := (.conflictDup 4 6 8 10)
theorem t82695_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,0,5,9,8,4] [] [] t82695 = true := by
  decide +kernel
def t82694 : CertTree := (.conflictDup 1 3 9 11)
theorem t82694_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,0,5,9,8,4] [] [] t82694 = true := by
  decide +kernel
def t82693 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82693_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,5,9,8,4] [10] [] t82693 = true := by
  decide +kernel
def t82692 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t82692_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,9,5,10,8,4] [] [] t82692 = true := by
  decide +kernel
def t82691 : CertTree := (.conflictDup 3 5 5 7)
theorem t82691_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,9,5,0,8,4] [] [] t82691 = true := by
  decide +kernel
def t82690 : CertTree := (.conflictDup 1 3 9 11)
theorem t82690_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,9,5,0,8,4] [] [] t82690 = true := by
  decide +kernel
def t82689 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82689_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,9,5,0,8,4] [10] [] t82689 = true := by
  decide +kernel
def t82688 : CertTree := (.conflictDup 3 6 8 11)
theorem t82688_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,5,10,8,4] [] [] t82688 = true := by
  decide +kernel
def t82687 : CertTree := (.conflictDup 3 5 6 8)
theorem t82687_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,10,5,0,8,4] [] [] t82687 = true := by
  decide +kernel
def t82686 : CertTree := (.conflictDup 1 3 9 11)
theorem t82686_ok : checkTreeNode 12 85 11 [1,2,10,6,9,7,0,5,0,8,4] [] [] t82686 = true := by
  decide +kernel
def t82685 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82685_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,5,0,8,4] [10] [] t82685 = true := by
  decide +kernel
def t82684 : CertTree := (.conflictDup 3 6 8 11)
theorem t82684_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,5,8,10,4] [] [] t82684 = true := by
  decide +kernel
def t82683 : CertTree := (.conflictDup 3 5 6 8)
theorem t82683_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,10,5,8,0,4] [] [] t82683 = true := by
  decide +kernel
def t82682 : CertTree := (.conflictDup 0 3 7 9)
theorem t82682_ok : checkTreeNode 12 85 11 [1,2,10,6,9,7,0,5,8,0,4] [] [] t82682 = true := by
  decide +kernel
def t82681 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82681_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,5,8,0,4] [10] [] t82681 = true := by
  decide +kernel
def t82680 : CertTree := (.conflictDup 4 6 7 9)
theorem t82680_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,5,10,9,4] [] [] t82680 = true := by
  decide +kernel
def t82679 : CertTree := (.conflictDup 4 6 6 8)
theorem t82679_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,10,5,0,9,4] [] [] t82679 = true := by
  decide +kernel
def t82678 : CertTree := (.conflictDup 0 3 9 11)
theorem t82678_ok : checkTreeNode 12 85 11 [1,2,10,6,8,7,0,5,0,9,4] [] [] t82678 = true := by
  decide +kernel
def t82677 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82677_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,5,0,9,4] [10] [] t82677 = true := by
  decide +kernel
def t82676 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82676_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,10,5,9,8,4] [] [] t82676 = true := by
  decide +kernel
def t82675 : CertTree := (.conflictDup 4 6 8 10)
theorem t82675_ok : checkTreeNode 12 85 11 [1,2,0,6,7,10,0,5,9,8,4] [] [] t82675 = true := by
  decide +kernel
def t82674 : CertTree := (.conflictDup 1 3 9 11)
theorem t82674_ok : checkTreeNode 12 85 11 [1,2,10,6,7,0,0,5,9,8,4] [] [] t82674 = true := by
  decide +kernel
def t82673 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t82673_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,0,5,9,8,4] [10] [] t82673 = true := by
  decide +kernel
def t82672 : CertTree := (.conflictDup 3 6 8 11)
theorem t82672_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,0,5,10,8,4] [] [] t82672 = true := by
  decide +kernel
def t82671 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t82671_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,10,5,0,8,4] [] [] t82671 = true := by
  decide +kernel
def t82670 : CertTree := (.conflictDup 1 3 9 11)
theorem t82670_ok : checkTreeNode 12 85 11 [1,2,10,6,7,9,0,5,0,8,4] [] [] t82670 = true := by
  decide +kernel
def t82669 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82669_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,0,5,0,8,4] [10] [] t82669 = true := by
  decide +kernel
def t82668 : CertTree := (.conflictDup 7 9 9 11)
theorem t82668_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,5,9,10,4] [] [] t82668 = true := by
  decide +kernel
def t82667 : CertTree := (.conflictDup 4 6 6 8)
theorem t82667_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,10,5,9,0,4] [] [] t82667 = true := by
  decide +kernel
def t82666 : CertTree := (.conflictDup 0 3 3 5)
theorem t82666_ok : checkTreeNode 12 85 11 [1,2,10,6,7,8,0,5,9,0,4] [] [] t82666 = true := by
  decide +kernel
def t82665 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82665_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,5,9,0,4] [10] [] t82665 = true := by
  decide +kernel
def t47036 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47036_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,9,5,8,7,4] [] [] t47036 = true := by
  decide +kernel
def t47035 : CertTree := (.branch false t82741 [(2,t82742),(4,t82743),(6,t82744)])
theorem t47035_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,0,5,8,7,4] [] [] t47035 = true := by
  dsimp only [t47035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82741_ok,t82742_ok,t82743_ok,t82744_ok]
  decide +kernel
def t47034 : CertTree := (.conflictDup 3 5 8 10)
theorem t47034_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,0,5,8,7,4] [] [] t47034 = true := by
  decide +kernel
def t47033 : CertTree := (.conflictDup 1 3 9 11)
theorem t47033_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,0,5,8,7,4] [] [] t47033 = true := by
  decide +kernel
def t47032 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t47032_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,0,5,8,7,4] [9] [] t47032 = true := by
  decide +kernel
def t47031 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47031_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,5,9,7,4] [] [] t47031 = true := by
  decide +kernel
def t47030 : CertTree := (.branch false t82737 [(2,t82738),(4,t82739),(8,t82740)])
theorem t47030_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,8,5,0,7,4] [] [] t47030 = true := by
  dsimp only [t47030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82737_ok,t82738_ok,t82739_ok,t82740_ok]
  decide +kernel
def t47029 : CertTree := (.branch false t82733 [(2,t82734),(5,t82735),(8,t82736)])
theorem t47029_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,8,5,0,7,4] [] [] t47029 = true := by
  dsimp only [t47029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82733_ok,t82734_ok,t82735_ok,t82736_ok]
  decide +kernel
def t47028 : CertTree := (.conflictDup 1 3 9 11)
theorem t47028_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,8,5,0,7,4] [] [] t47028 = true := by
  decide +kernel
def t47027 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t47027_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,5,0,7,4] [9] [] t47027 = true := by
  decide +kernel
def t47026 : CertTree := (.branch false t82729 [(2,t82730),(4,t82731),(6,t82732)])
theorem t47026_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,5,9,7,4] [] [] t47026 = true := by
  dsimp only [t47026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82729_ok,t82730_ok,t82731_ok,t82732_ok]
  decide +kernel
def t47025 : CertTree := (.branch false t82725 [(2,t82726),(4,t82727),(8,t82728)])
theorem t47025_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,9,5,0,7,4] [] [] t47025 = true := by
  dsimp only [t47025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82725_ok,t82726_ok,t82727_ok,t82728_ok]
  decide +kernel
def t47024 : CertTree := (.branch false t82721 [(2,t82722),(6,t82723),(8,t82724)])
theorem t47024_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,0,5,0,7,4] [] [] t47024 = true := by
  dsimp only [t47024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82721_ok,t82722_ok,t82723_ok,t82724_ok]
  decide +kernel
def t47023 : CertTree := (.conflictDup 1 3 9 11)
theorem t47023_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,0,5,0,7,4] [] [] t47023 = true := by
  decide +kernel
def t47022 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t47022_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,5,0,7,4] [9] [] t47022 = true := by
  decide +kernel
def t47021 : CertTree := (.conflictDup 3 5 7 9)
theorem t47021_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,5,9,7,4] [] [] t47021 = true := by
  decide +kernel
def t47020 : CertTree := (.conflictDup 3 5 6 8)
theorem t47020_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,9,5,0,7,4] [] [] t47020 = true := by
  decide +kernel
def t47019 : CertTree := (.branch false t82717 [(2,t82718),(6,t82719),(8,t82720)])
theorem t47019_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,0,5,0,7,4] [] [] t47019 = true := by
  dsimp only [t47019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82717_ok,t82718_ok,t82719_ok,t82720_ok]
  decide +kernel
def t47018 : CertTree := (.conflictDup 1 3 9 11)
theorem t47018_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,0,5,0,7,4] [] [] t47018 = true := by
  decide +kernel
def t47017 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t47017_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,5,0,7,4] [9] [] t47017 = true := by
  decide +kernel
def t47016 : CertTree := (.branch false t82713 [(2,t82714),(4,t82715),(6,t82716)])
theorem t47016_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,5,7,9,4] [] [] t47016 = true := by
  dsimp only [t47016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82713_ok,t82714_ok,t82715_ok,t82716_ok]
  decide +kernel
def t47015 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47015_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,9,5,7,0,4] [] [] t47015 = true := by
  decide +kernel
def t47014 : CertTree := (.branch false t82709 [(2,t82710),(6,t82711),(9,t82712)])
theorem t47014_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,0,5,7,0,4] [] [] t47014 = true := by
  dsimp only [t47014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82709_ok,t82710_ok,t82711_ok,t82712_ok]
  decide +kernel
def t47013 : CertTree := (.conflictDup 0 3 7 9)
theorem t47013_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,0,5,7,0,4] [] [] t47013 = true := by
  decide +kernel
def t47012 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47012_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,5,7,0,4] [9] [] t47012 = true := by
  decide +kernel
def t47011 : CertTree := (.branch false t82705 [(2,t82706),(5,t82707),(6,t82708)])
theorem t47011_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,5,7,9,4] [] [] t47011 = true := by
  dsimp only [t47011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82705_ok,t82706_ok,t82707_ok,t82708_ok]
  decide +kernel
def t47010 : CertTree := (.conflictDup 3 5 6 8)
theorem t47010_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,9,5,7,0,4] [] [] t47010 = true := by
  decide +kernel
def t47009 : CertTree := (.branch false t82701 [(2,t82702),(6,t82703),(9,t82704)])
theorem t47009_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,0,5,7,0,4] [] [] t47009 = true := by
  dsimp only [t47009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82701_ok,t82702_ok,t82703_ok,t82704_ok]
  decide +kernel
def t47008 : CertTree := (.conflictDup 0 3 7 9)
theorem t47008_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,0,5,7,0,4] [] [] t47008 = true := by
  decide +kernel
def t47007 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t47007_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,5,7,0,4] [9] [] t47007 = true := by
  decide +kernel
def t47006 : CertTree := (.branch false t82697 [(2,t82698),(4,t82699),(8,t82700)])
theorem t47006_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,5,0,9,4] [] [] t47006 = true := by
  dsimp only [t47006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82697_ok,t82698_ok,t82699_ok,t82700_ok]
  decide +kernel
def t47005 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47005_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,5,9,0,4] [] [] t47005 = true := by
  decide +kernel
def t47004 : CertTree := (.conflictDup 3 5 5 7)
theorem t47004_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,7,5,0,0,4] [] [] t47004 = true := by
  decide +kernel
def t47003 : CertTree := (.conflictDup 0 3 6 8)
theorem t47003_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,7,5,0,0,4] [] [] t47003 = true := by
  decide +kernel
def t47002 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t47002_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,5,0,0,4] [9] [] t47002 = true := by
  decide +kernel
def t47001 : CertTree := (.branch false t82693 [(2,t82694),(4,t82695),(6,t82696)])
theorem t47001_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,5,9,8,4] [] [] t47001 = true := by
  dsimp only [t47001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82693_ok,t82694_ok,t82695_ok,t82696_ok]
  decide +kernel
def t47000 : CertTree := (.branch false t82689 [(2,t82690),(4,t82691),(8,t82692)])
theorem t47000_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,9,5,0,8,4] [] [] t47000 = true := by
  dsimp only [t47000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82689_ok,t82690_ok,t82691_ok,t82692_ok]
  decide +kernel
def t46999 : CertTree := (.branch false t82685 [(2,t82686),(6,t82687),(8,t82688)])
theorem t46999_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,0,5,0,8,4] [] [] t46999 = true := by
  dsimp only [t46999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82685_ok,t82686_ok,t82687_ok,t82688_ok]
  decide +kernel
def t46998 : CertTree := (.conflictDup 0 3 9 11)
theorem t46998_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,0,5,0,8,4] [] [] t46998 = true := by
  decide +kernel
def t46997 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46997_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,5,0,8,4] [9] [] t46997 = true := by
  decide +kernel
def t46996 : CertTree := (.conflictDup 7 9 9 11)
theorem t46996_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,5,8,9,4] [] [] t46996 = true := by
  decide +kernel
def t46995 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46995_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,9,5,8,0,4] [] [] t46995 = true := by
  decide +kernel
def t46994 : CertTree := (.branch false t82681 [(2,t82682),(6,t82683),(9,t82684)])
theorem t46994_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,0,5,8,0,4] [] [] t46994 = true := by
  dsimp only [t46994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82681_ok,t82682_ok,t82683_ok,t82684_ok]
  decide +kernel
def t46993 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t46993_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,0,5,8,0,4] [] [] t46993 = true := by
  decide +kernel
def t46992 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t46992_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,5,8,0,4] [9] [] t46992 = true := by
  decide +kernel
def t46991 : CertTree := (.conflictDup 6 8 9 11)
theorem t46991_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,5,0,9,4] [] [] t46991 = true := by
  decide +kernel
def t46990 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46990_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,5,9,0,4] [] [] t46990 = true := by
  decide +kernel
def t46989 : CertTree := (.conflictDup 3 5 5 7)
theorem t46989_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,8,5,0,0,4] [] [] t46989 = true := by
  decide +kernel
def t46988 : CertTree := (.conflictDup 2 4 5 7)
theorem t46988_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,8,5,0,0,4] [] [] t46988 = true := by
  decide +kernel
def t46987 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46987_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,5,0,0,4] [9] [] t46987 = true := by
  decide +kernel
def t46986 : CertTree := (.branch false t82677 [(2,t82678),(6,t82679),(8,t82680)])
theorem t46986_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,5,0,9,4] [] [] t46986 = true := by
  dsimp only [t46986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82677_ok,t82678_ok,t82679_ok,t82680_ok]
  decide +kernel
def t46985 : CertTree := (.conflictDup 3 5 7 9)
theorem t46985_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,5,9,0,4] [] [] t46985 = true := by
  decide +kernel
def t46984 : CertTree := (.conflictDup 3 5 6 8)
theorem t46984_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,9,5,0,0,4] [] [] t46984 = true := by
  decide +kernel
def t46983 : CertTree := (.conflictDup 2 4 4 6)
theorem t46983_ok : checkTreeNode 12 85 10 [1,2,9,6,8,7,0,5,0,0,4] [] [] t46983 = true := by
  decide +kernel
def t46982 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t46982_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,5,0,0,4] [9] [] t46982 = true := by
  decide +kernel
def t46981 : CertTree := (.branch false t82673 [(2,t82674),(5,t82675),(6,t82676)])
theorem t46981_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,0,5,9,8,4] [] [] t46981 = true := by
  dsimp only [t46981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82673_ok,t82674_ok,t82675_ok,t82676_ok]
  decide +kernel
def t46980 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t46980_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,9,5,0,8,4] [] [] t46980 = true := by
  decide +kernel
def t46979 : CertTree := (.branch false t82669 [(2,t82670),(6,t82671),(8,t82672)])
theorem t46979_ok : checkTreeNode 12 85 10 [1,2,0,6,7,9,0,5,0,8,4] [] [] t46979 = true := by
  dsimp only [t46979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82669_ok,t82670_ok,t82671_ok,t82672_ok]
  decide +kernel
def t46978 : CertTree := (.conflictDup 0 3 9 11)
theorem t46978_ok : checkTreeNode 12 85 10 [1,2,9,6,7,0,0,5,0,8,4] [] [] t46978 = true := by
  decide +kernel
def t46977 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t46977_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,0,5,0,8,4] [9] [] t46977 = true := by
  decide +kernel
def t46976 : CertTree := (.conflictDup 3 5 9 11)
theorem t46976_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,5,0,9,4] [] [] t46976 = true := by
  decide +kernel
def t46975 : CertTree := (.branch false t82665 [(2,t82666),(6,t82667),(9,t82668)])
theorem t46975_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,5,9,0,4] [] [] t46975 = true := by
  dsimp only [t46975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82665_ok,t82666_ok,t82667_ok,t82668_ok]
  decide +kernel
def t46974 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t46974_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,9,5,0,0,4] [] [] t46974 = true := by
  decide +kernel
def t46973 : CertTree := (.conflictDup 2 4 4 6)
theorem t46973_ok : checkTreeNode 12 85 10 [1,2,9,6,7,8,0,5,0,0,4] [] [] t46973 = true := by
  decide +kernel
def t46972 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t46972_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,5,0,0,4] [9] [] t46972 = true := by
  decide +kernel
def t23882 : CertTree := (.branch false t47032 [(2,t47033),(4,t47034),(5,t47035),(6,t47036)])
theorem t23882_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,5,8,7,4] [] [] t23882 = true := by
  dsimp only [t23882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47032_ok,t47033_ok,t47034_ok,t47035_ok,t47036_ok]
  decide +kernel
def t23881 : CertTree := (.branch false t47027 [(2,t47028),(4,t47029),(5,t47030),(8,t47031)])
theorem t23881_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,5,0,7,4] [] [] t23881 = true := by
  dsimp only [t23881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47027_ok,t47028_ok,t47029_ok,t47030_ok,t47031_ok]
  decide +kernel
def t23880 : CertTree := (.branch false t47022 [(2,t47023),(4,t47024),(6,t47025),(8,t47026)])
theorem t23880_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,5,0,7,4] [] [] t23880 = true := by
  dsimp only [t23880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47022_ok,t47023_ok,t47024_ok,t47025_ok,t47026_ok]
  decide +kernel
def t23879 : CertTree := (.branch false t47017 [(2,t47018),(5,t47019),(6,t47020),(8,t47021)])
theorem t23879_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,5,0,7,4] [] [] t23879 = true := by
  dsimp only [t23879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47017_ok,t47018_ok,t47019_ok,t47020_ok,t47021_ok]
  decide +kernel
def t23878 : CertTree := (.conflictDup 0 3 9 11)
theorem t23878_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,5,0,7,4] [] [] t23878 = true := by
  decide +kernel
def t23877 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t23877_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,5,0,7,4] [8] [] t23877 = true := by
  decide +kernel
def t23876 : CertTree := (.conflictDup 7 9 9 11)
theorem t23876_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,5,7,8,4] [] [] t23876 = true := by
  decide +kernel
def t23875 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23875_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,5,7,0,4] [] [] t23875 = true := by
  decide +kernel
def t23874 : CertTree := (.branch false t47012 [(2,t47013),(4,t47014),(6,t47015),(9,t47016)])
theorem t23874_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,5,7,0,4] [] [] t23874 = true := by
  dsimp only [t23874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47012_ok,t47013_ok,t47014_ok,t47015_ok,t47016_ok]
  decide +kernel
def t23873 : CertTree := (.branch false t47007 [(2,t47008),(5,t47009),(6,t47010),(9,t47011)])
theorem t23873_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,5,7,0,4] [] [] t23873 = true := by
  dsimp only [t23873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47007_ok,t47008_ok,t47009_ok,t47010_ok,t47011_ok]
  decide +kernel
def t23872 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t23872_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,5,7,0,4] [] [] t23872 = true := by
  decide +kernel
def t23871 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t23871_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,5,7,0,4] [8] [] t23871 = true := by
  decide +kernel
def t23870 : CertTree := (.conflictDup 6 8 9 11)
theorem t23870_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,5,0,8,4] [] [] t23870 = true := by
  decide +kernel
def t23869 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23869_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,5,8,0,4] [] [] t23869 = true := by
  decide +kernel
def t23868 : CertTree := (.branch false t47002 [(2,t47003),(4,t47004),(8,t47005),(9,t47006)])
theorem t23868_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,7,5,0,0,4] [] [] t23868 = true := by
  dsimp only [t23868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47002_ok,t47003_ok,t47004_ok,t47005_ok,t47006_ok]
  decide +kernel
def t23867 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23867_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,7,5,0,0,4] [] [] t23867 = true := by
  decide +kernel
def t23866 : CertTree := (.dual 10000 [(64,p 0x175cb4a04a4e44f18a40c51852882942),(1019,p 0x5d72d281293913c62902946),(63,p 0x5d725281293913c62902946),(128,p 0x175c94a089e2948),(382,p 0x5cb4a479a2948),(382,p 0x1725291a314a),(64,p 0x1525291a314a),(382,p 0x294a1a294a)] [])
theorem t23866_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,7,5,0,0,4] [] [] t23866 = true := by
  decide +kernel
def t23865 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t23865_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,5,0,0,4] [8] [] t23865 = true := by
  decide +kernel
def t23864 : CertTree := (.branch false t46997 [(2,t46998),(4,t46999),(6,t47000),(8,t47001)])
theorem t23864_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,5,0,8,4] [] [] t23864 = true := by
  dsimp only [t23864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46997_ok,t46998_ok,t46999_ok,t47000_ok,t47001_ok]
  decide +kernel
def t23863 : CertTree := (.branch false t46992 [(2,t46993),(4,t46994),(6,t46995),(9,t46996)])
theorem t23863_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,5,8,0,4] [] [] t23863 = true := by
  dsimp only [t23863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46992_ok,t46993_ok,t46994_ok,t46995_ok,t46996_ok]
  decide +kernel
def t23862 : CertTree := (.branch false t46987 [(2,t46988),(4,t46989),(8,t46990),(9,t46991)])
theorem t23862_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,8,5,0,0,4] [] [] t23862 = true := by
  dsimp only [t23862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46987_ok,t46988_ok,t46989_ok,t46990_ok,t46991_ok]
  decide +kernel
def t23861 : CertTree := (.branch false t46982 [(2,t46983),(6,t46984),(8,t46985),(9,t46986)])
theorem t23861_ok : checkTreeNode 12 85 9 [1,2,0,6,8,7,0,5,0,0,4] [] [] t23861 = true := by
  dsimp only [t23861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46982_ok,t46983_ok,t46984_ok,t46985_ok,t46986_ok]
  decide +kernel
def t23860 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t23860_ok : checkTreeNode 12 85 9 [1,2,8,6,0,7,0,5,0,0,4] [] [] t23860 = true := by
  decide +kernel
def t23859 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t23859_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,5,0,0,4] [8] [] t23859 = true := by
  decide +kernel
def t23858 : CertTree := (.branch false t46977 [(2,t46978),(5,t46979),(6,t46980),(8,t46981)])
theorem t23858_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,5,0,8,4] [] [] t23858 = true := by
  dsimp only [t23858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46977_ok,t46978_ok,t46979_ok,t46980_ok,t46981_ok]
  decide +kernel
def t23857 : CertTree := (.conflictDup 3 5 7 9)
theorem t23857_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,5,8,0,4] [] [] t23857 = true := by
  decide +kernel
def t23856 : CertTree := (.conflictDup 3 5 6 8)
theorem t23856_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,8,5,0,0,4] [] [] t23856 = true := by
  decide +kernel
def t23855 : CertTree := (.branch false t46972 [(2,t46973),(6,t46974),(8,t46975),(9,t46976)])
theorem t23855_ok : checkTreeNode 12 85 9 [1,2,0,6,7,8,0,5,0,0,4] [] [] t23855 = true := by
  dsimp only [t23855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46972_ok,t46973_ok,t46974_ok,t46975_ok,t46976_ok]
  decide +kernel
def t23854 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t23854_ok : checkTreeNode 12 85 9 [1,2,8,6,7,0,0,5,0,0,4] [] [] t23854 = true := by
  decide +kernel
def t23853 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t23853_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,5,0,0,4] [8] [] t23853 = true := by
  decide +kernel
def t11385 : CertTree := (.branch false t23877 [(2,t23878),(4,t23879),(5,t23880),(6,t23881),(8,t23882)])
theorem t11385_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,5,0,7,4] [] [] t11385 = true := by
  dsimp only [t11385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23877_ok,t23878_ok,t23879_ok,t23880_ok,t23881_ok,t23882_ok]
  decide +kernel
def t11384 : CertTree := (.branch false t23871 [(2,t23872),(4,t23873),(5,t23874),(6,t23875),(9,t23876)])
theorem t11384_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,5,7,0,4] [] [] t11384 = true := by
  dsimp only [t11384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23871_ok,t23872_ok,t23873_ok,t23874_ok,t23875_ok,t23876_ok]
  decide +kernel
def t11383 : CertTree := (.branch false t23865 [(2,t23866),(4,t23867),(5,t23868),(8,t23869),(9,t23870)])
theorem t11383_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,7,5,0,0,4] [] [] t11383 = true := by
  dsimp only [t11383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23865_ok,t23866_ok,t23867_ok,t23868_ok,t23869_ok,t23870_ok]
  decide +kernel
def t11382 : CertTree := (.branch false t23859 [(2,t23860),(4,t23861),(6,t23862),(8,t23863),(9,t23864)])
theorem t11382_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,0,5,0,0,4] [] [] t11382 = true := by
  dsimp only [t11382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23859_ok,t23860_ok,t23861_ok,t23862_ok,t23863_ok,t23864_ok]
  decide +kernel
def t11381 : CertTree := (.branch false t23853 [(2,t23854),(5,t23855),(6,t23856),(8,t23857),(9,t23858)])
theorem t11381_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,0,5,0,0,4] [] [] t11381 = true := by
  dsimp only [t11381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23853_ok,t23854_ok,t23855_ok,t23856_ok,t23857_ok,t23858_ok]
  decide +kernel
def t11380 : CertTree := (.dual 10000 [(64,p 0x2eb96941344f18a40c51852882942),(1019,p 0xbae5a504d13c62902946),(63,p 0xbae4a504d13c62902946),(128,p 0x5d725282289e2948),(382,p 0x172d292279a2948),(382,p 0x5c94a479a314a),(64,p 0x5494a479a314a),(382,p 0xa52879a294a)] [])
theorem t11380_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,0,5,0,0,4] [] [] t11380 = true := by
  decide +kernel
def t11379 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t11379_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,5,0,0,4] [7] [] t11379 = true := by
  decide +kernel
def t4582 : CertTree := (.branch false t11379 [(2,t11380),(4,t11381),(5,t11382),(6,t11383),(8,t11384),(9,t11385)])
theorem t4582_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,0,5,0,0,4] [] [] t4582 = true := by
  dsimp only [t4582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11379_ok,t11380_ok,t11381_ok,t11382_ok,t11383_ok,t11384_ok,t11385_ok]
  decide +kernel
end Pure12L85
