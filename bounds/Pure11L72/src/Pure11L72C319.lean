import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229720 : CertTree := (.conflictDup 0 3 6 10)
theorem t229720_ok : checkTreeNode 11 72 17 [6,9,11,1,13,4,16,3,5,2] [] [] t229720 = true := by
  decide +kernel
def t229719 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229719_ok : checkTreeNode 11 72 17 [6,9,11,1,13,4,0,3,5,2] [16] [] t229719 = true := by
  decide +kernel
def t228249 : CertTree := (.branch false t229719 [(6,t229720)])
theorem t228249_ok : checkTreeNode 11 72 16 [6,9,11,1,13,4,0,3,5,2] [] [] t228249 = true := by
  dsimp only [t228249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229719_ok,t229720_ok]
  decide +kernel
def t225299 : CertTree := (.advance 0 2 t228249)
theorem t225299_ok : checkTreeNode 11 72 15 [6,9,11,1,13,4,0,3,5,2] [] [] t225299 = true := by
  dsimp only [t225299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228249_ok]
  decide +kernel
def t219136 : CertTree := (.conflictDup 1 4 6 9)
theorem t219136_ok : checkTreeNode 11 72 14 [6,9,11,1,0,4,13,3,5,2] [] [] t219136 = true := by
  decide +kernel
def t219135 : CertTree := (.advance 3 5 t225299)
theorem t219135_ok : checkTreeNode 11 72 14 [6,9,11,1,13,4,0,3,5,2] [] [] t219135 = true := by
  dsimp only [t219135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225299_ok]
  decide +kernel
def t219134 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t219134_ok : checkTreeNode 11 72 14 [6,9,11,1,0,4,0,3,5,2] [13] [] t219134 = true := by
  decide +kernel
def t205557 : CertTree := (.branch false t219134 [(4,t219135),(6,t219136)])
theorem t205557_ok : checkTreeNode 11 72 13 [6,9,11,1,0,4,0,3,5,2] [] [] t205557 = true := by
  dsimp only [t205557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219134_ok,t219135_ok,t219136_ok]
  decide +kernel
def t180579 : CertTree := (.conflictDup 0 2 5 7)
theorem t180579_ok : checkTreeNode 11 72 12 [6,9,0,1,0,4,11,3,5,2] [] [] t180579 = true := by
  decide +kernel
def t180578 : CertTree := (.conflictDup 0 2 4 6)
theorem t180578_ok : checkTreeNode 11 72 12 [6,9,0,1,11,4,0,3,5,2] [] [] t180578 = true := by
  decide +kernel
def t180577 : CertTree := (.advance 2 4 t205557)
theorem t180577_ok : checkTreeNode 11 72 12 [6,9,11,1,0,4,0,3,5,2] [] [] t180577 = true := by
  dsimp only [t180577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205557_ok]
  decide +kernel
def t180576 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t180576_ok : checkTreeNode 11 72 12 [6,9,0,1,0,4,0,3,5,2] [11] [] t180576 = true := by
  decide +kernel
def t146934 : CertTree := (.branch false t180576 [(2,t180577),(4,t180578),(6,t180579)])
theorem t146934_ok : checkTreeNode 11 72 11 [6,9,0,1,0,4,0,3,5,2] [] [] t146934 = true := by
  dsimp only [t146934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180576_ok,t180577_ok,t180578_ok,t180579_ok]
  decide +kernel
def t146933 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t146933_ok : checkTreeNode 11 72 11 [7,5,0,1,0,4,10,3,6,2] [] [] t146933 = true := by
  decide +kernel
def t146932 : CertTree := (.conflictDup 3 5 7 10)
theorem t146932_ok : checkTreeNode 11 72 11 [7,5,0,1,10,4,0,3,6,2] [] [] t146932 = true := by
  decide +kernel
def t146931 : CertTree := (.conflictDup 2 4 7 10)
theorem t146931_ok : checkTreeNode 11 72 11 [7,5,10,1,0,4,0,3,6,2] [] [] t146931 = true := by
  decide +kernel
def t146930 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t146930_ok : checkTreeNode 11 72 11 [7,5,0,1,0,4,0,3,6,2] [10] [] t146930 = true := by
  decide +kernel
def t146929 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t146929_ok : checkTreeNode 11 72 11 [5,7,0,1,0,4,10,3,6,2] [] [] t146929 = true := by
  decide +kernel
def t146928 : CertTree := (.conflictDup 3 5 7 10)
theorem t146928_ok : checkTreeNode 11 72 11 [5,7,0,1,10,4,0,3,6,2] [] [] t146928 = true := by
  decide +kernel
def t146927 : CertTree := (.conflictDup 2 4 7 10)
theorem t146927_ok : checkTreeNode 11 72 11 [5,7,10,1,0,4,0,3,6,2] [] [] t146927 = true := by
  decide +kernel
def t146926 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t146926_ok : checkTreeNode 11 72 11 [5,7,0,1,0,4,0,3,6,2] [10] [] t146926 = true := by
  decide +kernel
def t107708 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t107708_ok : checkTreeNode 11 72 10 [6,0,0,1,0,4,9,3,5,2] [] [] t107708 = true := by
  decide +kernel
def t107707 : CertTree := (.conflictDup 3 5 7 10)
theorem t107707_ok : checkTreeNode 11 72 10 [6,0,0,1,9,4,0,3,5,2] [] [] t107707 = true := by
  decide +kernel
def t107706 : CertTree := (.conflictDup 2 4 7 10)
theorem t107706_ok : checkTreeNode 11 72 10 [6,0,9,1,0,4,0,3,5,2] [] [] t107706 = true := by
  decide +kernel
def t107705 : CertTree := (.advance 7 10 t146934)
theorem t107705_ok : checkTreeNode 11 72 10 [6,9,0,1,0,4,0,3,5,2] [] [] t107705 = true := by
  dsimp only [t107705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146934_ok]
  decide +kernel
def t107704 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107704_ok : checkTreeNode 11 72 10 [6,0,0,1,0,4,0,3,5,2] [9] [] t107704 = true := by
  decide +kernel
def t107703 : CertTree := (.branch false t146930 [(2,t146931),(4,t146932),(6,t146933)])
theorem t107703_ok : checkTreeNode 11 72 10 [7,5,0,1,0,4,0,3,6,2] [] [] t107703 = true := by
  dsimp only [t107703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146930_ok,t146931_ok,t146932_ok,t146933_ok]
  decide +kernel
def t107702 : CertTree := (.branch false t146926 [(2,t146927),(4,t146928),(6,t146929)])
theorem t107702_ok : checkTreeNode 11 72 10 [5,7,0,1,0,4,0,3,6,2] [] [] t107702 = true := by
  dsimp only [t107702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146926_ok,t146927_ok,t146928_ok,t146929_ok]
  decide +kernel
def t68320 : CertTree := (.branch false t107704 [(1,t107705),(2,t107706),(4,t107707),(6,t107708)])
theorem t68320_ok : checkTreeNode 11 72 9 [6,0,0,1,0,4,0,3,5,2] [] [] t68320 = true := by
  dsimp only [t68320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107704_ok,t107705_ok,t107706_ok,t107707_ok,t107708_ok]
  decide +kernel
def t68319 : CertTree := (.advance 7 9 t107703)
theorem t68319_ok : checkTreeNode 11 72 9 [7,5,0,1,0,4,0,3,6,2] [] [] t68319 = true := by
  dsimp only [t68319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107703_ok]
  decide +kernel
def t68318 : CertTree := (.conflictDup 5 7 7 10)
theorem t68318_ok : checkTreeNode 11 72 9 [6,5,0,1,0,4,8,3,7,2] [] [] t68318 = true := by
  decide +kernel
def t68317 : CertTree := (.conflictDup 3 5 8 10)
theorem t68317_ok : checkTreeNode 11 72 9 [6,5,0,1,8,4,0,3,7,2] [] [] t68317 = true := by
  decide +kernel
def t68316 : CertTree := (.conflictDup 2 4 8 10)
theorem t68316_ok : checkTreeNode 11 72 9 [6,5,8,1,0,4,0,3,7,2] [] [] t68316 = true := by
  decide +kernel
def t68315 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68315_ok : checkTreeNode 11 72 9 [6,5,0,1,0,4,0,3,7,2] [8] [] t68315 = true := by
  decide +kernel
def t68314 : CertTree := (.advance 7 9 t107702)
theorem t68314_ok : checkTreeNode 11 72 9 [5,7,0,1,0,4,0,3,6,2] [] [] t68314 = true := by
  dsimp only [t68314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107702_ok]
  decide +kernel
def t68313 : CertTree := (.conflictDup 5 7 7 10)
theorem t68313_ok : checkTreeNode 11 72 9 [5,6,0,1,0,4,8,3,7,2] [] [] t68313 = true := by
  decide +kernel
def t68312 : CertTree := (.conflictDup 3 5 8 10)
theorem t68312_ok : checkTreeNode 11 72 9 [5,6,0,1,8,4,0,3,7,2] [] [] t68312 = true := by
  decide +kernel
def t68311 : CertTree := (.conflictDup 2 4 8 10)
theorem t68311_ok : checkTreeNode 11 72 9 [5,6,8,1,0,4,0,3,7,2] [] [] t68311 = true := by
  decide +kernel
def t68310 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68310_ok : checkTreeNode 11 72 9 [5,6,0,1,0,4,0,3,7,2] [8] [] t68310 = true := by
  decide +kernel
def t36748 : CertTree := (.advance 7 9 t68320)
theorem t36748_ok : checkTreeNode 11 72 8 [6,0,0,1,0,4,0,3,5,2] [] [] t36748 = true := by
  dsimp only [t36748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68320_ok]
  decide +kernel
def t36747 : CertTree := (.conflictDup 5 7 7 10)
theorem t36747_ok : checkTreeNode 11 72 8 [0,5,0,1,0,4,7,3,6,2] [] [] t36747 = true := by
  decide +kernel
def t36746 : CertTree := (.conflictDup 3 5 8 10)
theorem t36746_ok : checkTreeNode 11 72 8 [0,5,0,1,7,4,0,3,6,2] [] [] t36746 = true := by
  decide +kernel
def t36745 : CertTree := (.conflictDup 2 4 8 10)
theorem t36745_ok : checkTreeNode 11 72 8 [0,5,7,1,0,4,0,3,6,2] [] [] t36745 = true := by
  decide +kernel
def t36744 : CertTree := (.advance 8 10 t68319)
theorem t36744_ok : checkTreeNode 11 72 8 [7,5,0,1,0,4,0,3,6,2] [] [] t36744 = true := by
  dsimp only [t36744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68319_ok]
  decide +kernel
def t36743 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36743_ok : checkTreeNode 11 72 8 [0,5,0,1,0,4,0,3,6,2] [7] [] t36743 = true := by
  decide +kernel
def t36742 : CertTree := (.branch false t68315 [(2,t68316),(4,t68317),(6,t68318)])
theorem t36742_ok : checkTreeNode 11 72 8 [6,5,0,1,0,4,0,3,7,2] [] [] t36742 = true := by
  dsimp only [t36742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68315_ok,t68316_ok,t68317_ok,t68318_ok]
  decide +kernel
def t36741 : CertTree := (.conflictDup 0 2 5 7)
theorem t36741_ok : checkTreeNode 11 72 8 [6,5,0,1,0,4,7,3,0,2] [] [] t36741 = true := by
  decide +kernel
def t36740 : CertTree := (.conflictDup 0 2 4 6)
theorem t36740_ok : checkTreeNode 11 72 8 [6,5,0,1,7,4,0,3,0,2] [] [] t36740 = true := by
  decide +kernel
def t36739 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36739_ok : checkTreeNode 11 72 8 [6,5,7,1,0,4,0,3,0,2] [] [] t36739 = true := by
  decide +kernel
def t36738 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36738_ok : checkTreeNode 11 72 8 [6,5,0,1,0,4,0,3,0,2] [7] [] t36738 = true := by
  decide +kernel
def t36737 : CertTree := (.conflictDup 5 7 7 10)
theorem t36737_ok : checkTreeNode 11 72 8 [5,0,0,1,0,4,7,3,6,2] [] [] t36737 = true := by
  decide +kernel
def t36736 : CertTree := (.conflictDup 3 5 8 10)
theorem t36736_ok : checkTreeNode 11 72 8 [5,0,0,1,7,4,0,3,6,2] [] [] t36736 = true := by
  decide +kernel
def t36735 : CertTree := (.conflictDup 2 4 8 10)
theorem t36735_ok : checkTreeNode 11 72 8 [5,0,7,1,0,4,0,3,6,2] [] [] t36735 = true := by
  decide +kernel
def t36734 : CertTree := (.advance 8 10 t68314)
theorem t36734_ok : checkTreeNode 11 72 8 [5,7,0,1,0,4,0,3,6,2] [] [] t36734 = true := by
  dsimp only [t36734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68314_ok]
  decide +kernel
def t36733 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36733_ok : checkTreeNode 11 72 8 [5,0,0,1,0,4,0,3,6,2] [7] [] t36733 = true := by
  decide +kernel
def t36732 : CertTree := (.branch false t68310 [(2,t68311),(4,t68312),(6,t68313)])
theorem t36732_ok : checkTreeNode 11 72 8 [5,6,0,1,0,4,0,3,7,2] [] [] t36732 = true := by
  dsimp only [t36732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68310_ok,t68311_ok,t68312_ok,t68313_ok]
  decide +kernel
def t36731 : CertTree := (.conflictDup 0 2 5 7)
theorem t36731_ok : checkTreeNode 11 72 8 [5,6,0,1,0,4,7,3,0,2] [] [] t36731 = true := by
  decide +kernel
def t36730 : CertTree := (.conflictDup 0 2 4 6)
theorem t36730_ok : checkTreeNode 11 72 8 [5,6,0,1,7,4,0,3,0,2] [] [] t36730 = true := by
  decide +kernel
def t36729 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36729_ok : checkTreeNode 11 72 8 [5,6,7,1,0,4,0,3,0,2] [] [] t36729 = true := by
  decide +kernel
def t36728 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36728_ok : checkTreeNode 11 72 8 [5,6,0,1,0,4,0,3,0,2] [7] [] t36728 = true := by
  decide +kernel
def t17129 : CertTree := (.conflictDup 5 7 7 10)
theorem t17129_ok : checkTreeNode 11 72 7 [0,0,0,1,0,4,6,3,5,2] [] [] t17129 = true := by
  decide +kernel
def t17128 : CertTree := (.conflictDup 3 5 8 10)
theorem t17128_ok : checkTreeNode 11 72 7 [0,0,0,1,6,4,0,3,5,2] [] [] t17128 = true := by
  decide +kernel
def t17127 : CertTree := (.conflictDup 2 4 8 10)
theorem t17127_ok : checkTreeNode 11 72 7 [0,0,6,1,0,4,0,3,5,2] [] [] t17127 = true := by
  decide +kernel
def t17126 : CertTree := (.dual 10000 [(833,p 0x2a41cc3462904883105),(1667,p 0x2239cc3462904883105),(5000,p 0x3)] [])
theorem t17126_ok : checkTreeNode 11 72 7 [0,6,0,1,0,4,0,3,5,2] [] [] t17126 = true := by
  decide +kernel
def t17125 : CertTree := (.advance 8 10 t36748)
theorem t17125_ok : checkTreeNode 11 72 7 [6,0,0,1,0,4,0,3,5,2] [] [] t17125 = true := by
  dsimp only [t17125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36748_ok]
  decide +kernel
def t17124 : CertTree := (.dual 30 [(1,p 0x54a39888e520d2cb),(2,p 0x54839878c520b249),(2,p 0x3c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t17124_ok : checkTreeNode 11 72 7 [0,0,0,1,0,4,0,3,5,2] [6] [] t17124 = true := by
  decide +kernel
def t17123 : CertTree := (.branch false t36743 [(0,t36744),(2,t36745),(4,t36746),(6,t36747)])
theorem t17123_ok : checkTreeNode 11 72 7 [0,5,0,1,0,4,0,3,6,2] [] [] t17123 = true := by
  dsimp only [t17123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36743_ok,t36744_ok,t36745_ok,t36746_ok,t36747_ok]
  decide +kernel
def t17122 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t17122_ok : checkTreeNode 11 72 7 [0,5,0,1,0,4,6,3,0,2] [] [] t17122 = true := by
  decide +kernel
def t17121 : CertTree := (.dual 10 [(1,p 0xa94941520e610728839068a310b),(4,p 0x129483)] [])
theorem t17121_ok : checkTreeNode 11 72 7 [0,5,0,1,6,4,0,3,0,2] [] [] t17121 = true := by
  decide +kernel
def t17120 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t17120_ok : checkTreeNode 11 72 7 [0,5,6,1,0,4,0,3,0,2] [] [] t17120 = true := by
  decide +kernel
def t17119 : CertTree := (.branch false t36738 [(2,t36739),(4,t36740),(6,t36741),(8,t36742)])
theorem t17119_ok : checkTreeNode 11 72 7 [6,5,0,1,0,4,0,3,0,2] [] [] t17119 = true := by
  dsimp only [t17119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36738_ok,t36739_ok,t36740_ok,t36741_ok,t36742_ok]
  decide +kernel
def t17118 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t17118_ok : checkTreeNode 11 72 7 [0,5,0,1,0,4,0,3,0,2] [6] [] t17118 = true := by
  decide +kernel
def t17117 : CertTree := (.branch false t36733 [(1,t36734),(2,t36735),(4,t36736),(6,t36737)])
theorem t17117_ok : checkTreeNode 11 72 7 [5,0,0,1,0,4,0,3,6,2] [] [] t17117 = true := by
  dsimp only [t17117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36733_ok,t36734_ok,t36735_ok,t36736_ok,t36737_ok]
  decide +kernel
def t17116 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t17116_ok : checkTreeNode 11 72 7 [5,0,0,1,0,4,6,3,0,2] [] [] t17116 = true := by
  decide +kernel
def t17115 : CertTree := (.dual 10000 [(714,p 0xa94941528e610728839069a2882),(179,p 0x2a525044739848a1082),(893,p 0xa94940739c48a1082),(1428,p 0x1084)] [])
theorem t17115_ok : checkTreeNode 11 72 7 [5,0,0,1,6,4,0,3,0,2] [] [] t17115 = true := by
  decide +kernel
def t17114 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t17114_ok : checkTreeNode 11 72 7 [5,0,6,1,0,4,0,3,0,2] [] [] t17114 = true := by
  decide +kernel
def t17113 : CertTree := (.branch false t36728 [(2,t36729),(4,t36730),(6,t36731),(8,t36732)])
theorem t17113_ok : checkTreeNode 11 72 7 [5,6,0,1,0,4,0,3,0,2] [] [] t17113 = true := by
  dsimp only [t17113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36728_ok,t36729_ok,t36730_ok,t36731_ok,t36732_ok]
  decide +kernel
def t17112 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t17112_ok : checkTreeNode 11 72 7 [5,0,0,1,0,4,0,3,0,2] [6] [] t17112 = true := by
  decide +kernel
def t6057 : CertTree := (.branch false t17124 [(0,t17125),(1,t17126),(2,t17127),(4,t17128),(6,t17129)])
theorem t6057_ok : checkTreeNode 11 72 6 [0,0,0,1,0,4,0,3,5,2] [] [] t6057 = true := by
  dsimp only [t6057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17124_ok,t17125_ok,t17126_ok,t17127_ok,t17128_ok,t17129_ok]
  decide +kernel
def t6056 : CertTree := (.dual 10001 [(159,p 0x15292814938a49878e520f3cf),(952,p 0x15292814938a49878e520d249),(1111,p 0x4a52145),(2857,p 0x3)] [])
theorem t6056_ok : checkTreeNode 11 72 6 [0,0,0,1,0,4,5,3,0,2] [] [] t6056 = true := by
  decide +kernel
def t6055 : CertTree := (.dual 10000 [(588,p 0x1529282a49cc20e510720d2cb),(294,p 0x1529282a41cc1ce50e720b2cb),(491,p 0x15292810738b145),(196,p 0xa4a439ce143),(1764,p 0x4a52143)] [])
theorem t6055_ok : checkTreeNode 11 72 6 [0,0,0,1,5,4,0,3,0,2] [] [] t6055 = true := by
  decide +kernel
def t6054 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t6054_ok : checkTreeNode 11 72 6 [0,0,5,1,0,4,0,3,0,2] [] [] t6054 = true := by
  decide +kernel
def t6053 : CertTree := (.branch false t17118 [(0,t17119),(2,t17120),(4,t17121),(6,t17122),(8,t17123)])
theorem t6053_ok : checkTreeNode 11 72 6 [0,5,0,1,0,4,0,3,0,2] [] [] t6053 = true := by
  dsimp only [t6053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17118_ok,t17119_ok,t17120_ok,t17121_ok,t17122_ok,t17123_ok]
  decide +kernel
def t6052 : CertTree := (.branch false t17112 [(1,t17113),(2,t17114),(4,t17115),(6,t17116),(8,t17117)])
theorem t6052_ok : checkTreeNode 11 72 6 [5,0,0,1,0,4,0,3,0,2] [] [] t6052 = true := by
  dsimp only [t6052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17112_ok,t17113_ok,t17114_ok,t17115_ok,t17116_ok,t17117_ok]
  decide +kernel
def t6051 : CertTree := (.dual 30 [(1,p 0x2a525054a39888e520d2cb),(2,p 0x2a525054839878c520b249),(2,p 0x2a52503c739868a52071c7),(1,p 0x14948739c294a145),(9,p 0x3)] [])
theorem t6051_ok : checkTreeNode 11 72 6 [0,0,0,1,0,4,0,3,0,2] [5] [] t6051 = true := by
  decide +kernel
def t1675 : CertTree := (.dual 30 [(1,p 0x2aaaa88e520d2cb),(2,p 0x2aaa278c520b249),(2,p 0x2a79e68a52071c7),(1,p 0x79a294a145),(9,p 0x3)] [])
theorem t1675_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,0,0,3,2] [4] [] t1675 = true := by
  decide +kernel
def t1674 : CertTree := (.dual 40 [(1,p 0xaa668c520d249),(2,p 0xaa268c520b245),(1,p 0x89a68c5209145),(9,p 0x89a58a5209145),(1,p 0x79a58a5209145),(4,p 0x318c143),(6,p 0xc6303)] [])
theorem t1674_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,0,3,4,2] [] [] t1674 = true := by
  decide +kernel
def t1673 : CertTree := (.dual 10001 [(253,p 0x2a525029272a890520b2c9),(380,p 0x2a5250292726890520b2c9),(633,p 0x2a525029272268c520b249),(253,p 0x2a525029271a58a5209145),(1266,p 0x143)] [])
theorem t1673_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,4,3,0,2] [] [] t1673 = true := by
  decide +kernel
def t1672 : CertTree := (.branch false t6051 [(0,t6052),(1,t6053),(2,t6054),(4,t6055),(6,t6056),(8,t6057)])
theorem t1672_ok : checkTreeNode 11 72 5 [0,0,0,1,0,4,0,3,0,2] [] [] t1672 = true := by
  dsimp only [t1672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6051_ok,t6052_ok,t6053_ok,t6054_ok,t6055_ok,t6056_ok,t6057_ok]
  decide +kernel
end Pure11L72
