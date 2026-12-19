import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230173 : CertTree := (.conflictDup 1 6 6 10)
theorem t230173_ok : checkTreeNode 11 72 18 [4,1,10,8,12,2,17,7,6,3] [] [] t230173 = true := by
  decide +kernel
def t230172 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t230172_ok : checkTreeNode 11 72 18 [4,1,10,8,12,2,0,7,6,3] [17] [] t230172 = true := by
  decide +kernel
def t229468 : CertTree := (.branch false t230172 [(6,t230173)])
theorem t229468_ok : checkTreeNode 11 72 17 [4,1,10,8,12,2,0,7,6,3] [] [] t229468 = true := by
  dsimp only [t229468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230172_ok,t230173_ok]
  decide +kernel
def t227630 : CertTree := (.advance 7 10 t229468)
theorem t227630_ok : checkTreeNode 11 72 16 [4,1,10,8,12,2,0,7,6,3] [] [] t227630 = true := by
  dsimp only [t227630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229468_ok]
  decide +kernel
def t227629 : CertTree := (.conflictDup 1 3 7 10)
theorem t227629_ok : checkTreeNode 11 72 16 [4,1,15,8,9,2,12,6,7,3] [] [] t227629 = true := by
  decide +kernel
def t227628 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227628_ok : checkTreeNode 11 72 16 [4,1,0,8,9,2,12,6,7,3] [15] [] t227628 = true := by
  decide +kernel
def t227627 : CertTree := (.conflictDup 1 5 6 9)
theorem t227627_ok : checkTreeNode 11 72 16 [4,1,7,14,9,2,15,6,10,3] [] [] t227627 = true := by
  decide +kernel
def t227626 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t227626_ok : checkTreeNode 11 72 16 [4,1,7,14,9,2,0,6,10,3] [15] [] t227626 = true := by
  decide +kernel
def t224198 : CertTree := (.advance 0 3 t227630)
theorem t224198_ok : checkTreeNode 11 72 15 [4,1,10,8,12,2,0,7,6,3] [] [] t224198 = true := by
  dsimp only [t224198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227630_ok]
  decide +kernel
def t224197 : CertTree := (.branch false t227628 [(2,t227629)])
theorem t224197_ok : checkTreeNode 11 72 15 [4,1,0,8,9,2,12,6,7,3] [] [] t224197 = true := by
  dsimp only [t224197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227628_ok,t227629_ok]
  decide +kernel
def t224196 : CertTree := (.conflictDup 5 7 7 9)
theorem t224196_ok : checkTreeNode 11 72 15 [4,1,7,0,9,2,14,6,10,3] [] [] t224196 = true := by
  decide +kernel
def t224195 : CertTree := (.branch false t227626 [(6,t227627)])
theorem t224195_ok : checkTreeNode 11 72 15 [4,1,7,14,9,2,0,6,10,3] [] [] t224195 = true := by
  dsimp only [t224195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227626_ok,t227627_ok]
  decide +kernel
def t224194 : CertTree := (.dual 1 [] [])
theorem t224194_ok : checkTreeNode 11 72 15 [4,1,7,0,9,2,0,6,10,3] [14] [] t224194 = true := by
  decide +kernel
def t216174 : CertTree := (.advance 4 6 t224198)
theorem t216174_ok : checkTreeNode 11 72 14 [4,1,10,8,12,2,0,7,6,3] [] [] t216174 = true := by
  dsimp only [t216174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224198_ok]
  decide +kernel
def t216173 : CertTree := (.conflictDup 1 4 7 9)
theorem t216173_ok : checkTreeNode 11 72 14 [4,1,11,7,0,2,8,13,6,3] [] [] t216173 = true := by
  decide +kernel
def t216172 : CertTree := (.conflictDup 0 4 4 7)
theorem t216172_ok : checkTreeNode 11 72 14 [4,1,11,7,13,2,8,0,6,3] [] [] t216172 = true := by
  decide +kernel
def t216171 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t216171_ok : checkTreeNode 11 72 14 [4,1,11,7,0,2,8,0,6,3] [13] [] t216171 = true := by
  decide +kernel
def t216170 : CertTree := (.advance 5 7 t224197)
theorem t216170_ok : checkTreeNode 11 72 14 [4,1,0,8,9,2,12,6,7,3] [] [] t216170 = true := by
  dsimp only [t216170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224197_ok]
  decide +kernel
def t216169 : CertTree := (.branch false t224194 [(3,t224195),(6,t224196)])
theorem t216169_ok : checkTreeNode 11 72 14 [4,1,7,0,9,2,0,6,10,3] [] [] t216169 = true := by
  dsimp only [t216169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224194_ok,t224195_ok,t224196_ok]
  decide +kernel
def t216168 : CertTree := (.conflictDup 3 5 7 10)
theorem t216168_ok : checkTreeNode 11 72 14 [4,1,0,13,9,2,6,12,7,3] [] [] t216168 = true := by
  decide +kernel
def t216167 : CertTree := (.conflictDup 0 3 6 8)
theorem t216167_ok : checkTreeNode 11 72 14 [4,1,13,0,9,2,6,12,7,3] [] [] t216167 = true := by
  decide +kernel
def t216166 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216166_ok : checkTreeNode 11 72 14 [4,1,0,0,9,2,6,12,7,3] [13] [] t216166 = true := by
  decide +kernel
def t216165 : CertTree := (.conflictDup 3 6 7 10)
theorem t216165_ok : checkTreeNode 11 72 14 [4,1,0,12,9,2,6,13,7,3] [] [] t216165 = true := by
  decide +kernel
def t216164 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216164_ok : checkTreeNode 11 72 14 [4,1,13,12,9,2,6,0,7,3] [] [] t216164 = true := by
  decide +kernel
def t216163 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216163_ok : checkTreeNode 11 72 14 [4,1,0,12,9,2,6,0,7,3] [13] [] t216163 = true := by
  decide +kernel
def t216162 : CertTree := (.conflictDup 2 4 7 9)
theorem t216162_ok : checkTreeNode 11 72 14 [4,1,11,9,0,2,6,13,7,3] [] [] t216162 = true := by
  decide +kernel
def t216161 : CertTree := (.conflictDup 1 4 4 7)
theorem t216161_ok : checkTreeNode 11 72 14 [4,1,11,9,13,2,6,0,7,3] [] [] t216161 = true := by
  decide +kernel
def t216160 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t216160_ok : checkTreeNode 11 72 14 [4,1,11,9,0,2,6,0,7,3] [13] [] t216160 = true := by
  decide +kernel
def t216159 : CertTree := (.conflictDup 1 3 8 10)
theorem t216159_ok : checkTreeNode 11 72 14 [4,1,13,10,7,2,6,12,11,3] [] [] t216159 = true := by
  decide +kernel
def t216158 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216158_ok : checkTreeNode 11 72 14 [4,1,0,10,7,2,6,12,11,3] [13] [] t216158 = true := by
  decide +kernel
def t216157 : CertTree := (.conflictDup 0 4 7 9)
theorem t216157_ok : checkTreeNode 11 72 14 [4,1,10,7,0,2,6,13,9,3] [] [] t216157 = true := by
  decide +kernel
def t216156 : CertTree := (.conflictDup 0 3 4 6)
theorem t216156_ok : checkTreeNode 11 72 14 [4,1,10,7,13,2,6,0,9,3] [] [] t216156 = true := by
  decide +kernel
def t216155 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216155_ok : checkTreeNode 11 72 14 [4,1,10,7,0,2,6,0,9,3] [13] [] t216155 = true := by
  decide +kernel
def t199742 : CertTree := (.conflictDup 3 5 6 8)
theorem t199742_ok : checkTreeNode 11 72 13 [4,1,0,11,8,2,12,7,6,3] [] [] t199742 = true := by
  decide +kernel
def t199741 : CertTree := (.conflictDup 1 3 7 9)
theorem t199741_ok : checkTreeNode 11 72 13 [4,1,12,11,8,2,0,7,6,3] [] [] t199741 = true := by
  decide +kernel
def t199740 : CertTree := (.dual 3 [(1,p 0x3c739839ca1c318818c2)] [])
theorem t199740_ok : checkTreeNode 11 72 13 [4,1,0,11,8,2,0,7,6,3] [12] [] t199740 = true := by
  decide +kernel
def t199739 : CertTree := (.conflictDup 1 4 6 8)
theorem t199739_ok : checkTreeNode 11 72 13 [4,1,10,8,0,2,12,7,6,3] [] [] t199739 = true := by
  decide +kernel
def t199738 : CertTree := (.advance 7 9 t216174)
theorem t199738_ok : checkTreeNode 11 72 13 [4,1,10,8,12,2,0,7,6,3] [] [] t199738 = true := by
  dsimp only [t199738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216174_ok]
  decide +kernel
def t199737 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t199737_ok : checkTreeNode 11 72 13 [4,1,10,8,0,2,0,7,6,3] [12] [] t199737 = true := by
  decide +kernel
def t199736 : CertTree := (.conflictDup 3 5 6 8)
theorem t199736_ok : checkTreeNode 11 72 13 [4,1,0,7,12,2,8,11,6,3] [] [] t199736 = true := by
  decide +kernel
def t199735 : CertTree := (.conflictDup 1 4 7 10)
theorem t199735_ok : checkTreeNode 11 72 13 [4,1,12,7,0,2,8,11,6,3] [] [] t199735 = true := by
  decide +kernel
def t199734 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199734_ok : checkTreeNode 11 72 13 [4,1,0,7,0,2,8,11,6,3] [12] [] t199734 = true := by
  decide +kernel
def t199733 : CertTree := (.conflictDup 4 7 7 10)
theorem t199733_ok : checkTreeNode 11 72 13 [4,1,0,7,11,2,8,12,6,3] [] [] t199733 = true := by
  decide +kernel
def t199732 : CertTree := (.conflictDup 1 3 4 6)
theorem t199732_ok : checkTreeNode 11 72 13 [4,1,12,7,11,2,8,0,6,3] [] [] t199732 = true := by
  decide +kernel
def t199731 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t199731_ok : checkTreeNode 11 72 13 [4,1,0,7,11,2,8,0,6,3] [12] [] t199731 = true := by
  decide +kernel
def t199730 : CertTree := (.branch false t216171 [(4,t216172),(7,t216173)])
theorem t199730_ok : checkTreeNode 11 72 13 [4,1,11,7,0,2,8,0,6,3] [] [] t199730 = true := by
  dsimp only [t199730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216171_ok,t216172_ok,t216173_ok]
  decide +kernel
def t199729 : CertTree := (.conflictDup 4 7 7 10)
theorem t199729_ok : checkTreeNode 11 72 13 [4,1,0,7,8,2,11,12,6,3] [] [] t199729 = true := by
  decide +kernel
def t199728 : CertTree := (.conflictDup 1 3 5 7)
theorem t199728_ok : checkTreeNode 11 72 13 [4,1,12,7,8,2,11,0,6,3] [] [] t199728 = true := by
  decide +kernel
def t199727 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t199727_ok : checkTreeNode 11 72 13 [4,1,0,7,8,2,11,0,6,3] [12] [] t199727 = true := by
  decide +kernel
def t199726 : CertTree := (.advance 7 9 t216170)
theorem t199726_ok : checkTreeNode 11 72 13 [4,1,0,8,9,2,12,6,7,3] [] [] t199726 = true := by
  dsimp only [t199726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216170_ok]
  decide +kernel
def t199725 : CertTree := (.conflictDup 1 3 7 9)
theorem t199725_ok : checkTreeNode 11 72 13 [4,1,12,8,9,2,0,6,7,3] [] [] t199725 = true := by
  decide +kernel
def t199724 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t199724_ok : checkTreeNode 11 72 13 [4,1,0,8,9,2,0,6,7,3] [12] [] t199724 = true := by
  decide +kernel
def t199723 : CertTree := (.advance 8 10 t216169)
theorem t199723_ok : checkTreeNode 11 72 13 [4,1,7,0,9,2,0,6,10,3] [] [] t199723 = true := by
  dsimp only [t199723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216169_ok]
  decide +kernel
def t199722 : CertTree := (.branch false t216166 [(2,t216167),(3,t216168)])
theorem t199722_ok : checkTreeNode 11 72 13 [4,1,0,0,9,2,6,12,7,3] [] [] t199722 = true := by
  dsimp only [t199722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216166_ok,t216167_ok,t216168_ok]
  decide +kernel
def t199721 : CertTree := (.branch false t216163 [(2,t216164),(7,t216165)])
theorem t199721_ok : checkTreeNode 11 72 13 [4,1,0,12,9,2,6,0,7,3] [] [] t199721 = true := by
  dsimp only [t199721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216163_ok,t216164_ok,t216165_ok]
  decide +kernel
def t199720 : CertTree := (.conflictDup 0 3 4 7)
theorem t199720_ok : checkTreeNode 11 72 13 [4,1,12,0,9,2,6,0,7,3] [] [] t199720 = true := by
  decide +kernel
def t199719 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t199719_ok : checkTreeNode 11 72 13 [4,1,0,0,9,2,6,0,7,3] [12] [] t199719 = true := by
  decide +kernel
def t199718 : CertTree := (.conflictDup 3 5 7 10)
theorem t199718_ok : checkTreeNode 11 72 13 [4,1,0,9,12,2,6,11,7,3] [] [] t199718 = true := by
  decide +kernel
def t199717 : CertTree := (.conflictDup 2 4 7 10)
theorem t199717_ok : checkTreeNode 11 72 13 [4,1,12,9,0,2,6,11,7,3] [] [] t199717 = true := by
  decide +kernel
def t199716 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199716_ok : checkTreeNode 11 72 13 [4,1,0,9,0,2,6,11,7,3] [12] [] t199716 = true := by
  decide +kernel
def t199715 : CertTree := (.conflictDup 3 6 7 10)
theorem t199715_ok : checkTreeNode 11 72 13 [4,1,0,9,11,2,6,12,7,3] [] [] t199715 = true := by
  decide +kernel
def t199714 : CertTree := (.conflictDup 1 3 4 6)
theorem t199714_ok : checkTreeNode 11 72 13 [4,1,12,9,11,2,6,0,7,3] [] [] t199714 = true := by
  decide +kernel
def t199713 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t199713_ok : checkTreeNode 11 72 13 [4,1,0,9,11,2,6,0,7,3] [12] [] t199713 = true := by
  decide +kernel
def t199712 : CertTree := (.branch false t216160 [(4,t216161),(7,t216162)])
theorem t199712_ok : checkTreeNode 11 72 13 [4,1,11,9,0,2,6,0,7,3] [] [] t199712 = true := by
  dsimp only [t199712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216160_ok,t216161_ok,t216162_ok]
  decide +kernel
def t199711 : CertTree := (.conflictDup 5 8 8 10)
theorem t199711_ok : checkTreeNode 11 72 13 [4,1,0,10,9,2,6,7,12,3] [] [] t199711 = true := by
  decide +kernel
def t199710 : CertTree := (.conflictDup 1 3 6 8)
theorem t199710_ok : checkTreeNode 11 72 13 [4,1,12,10,9,2,6,7,0,3] [] [] t199710 = true := by
  decide +kernel
def t199709 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t199709_ok : checkTreeNode 11 72 13 [4,1,0,10,9,2,6,7,0,3] [12] [] t199709 = true := by
  decide +kernel
def t199708 : CertTree := (.conflictDup 3 6 7 9)
theorem t199708_ok : checkTreeNode 11 72 13 [4,1,0,12,7,2,6,11,10,3] [] [] t199708 = true := by
  decide +kernel
def t199707 : CertTree := (.conflictDup 1 3 8 10)
theorem t199707_ok : checkTreeNode 11 72 13 [4,1,12,0,7,2,6,11,10,3] [] [] t199707 = true := by
  decide +kernel
def t199706 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199706_ok : checkTreeNode 11 72 13 [4,1,0,0,7,2,6,11,10,3] [12] [] t199706 = true := by
  decide +kernel
def t199705 : CertTree := (.conflictDup 3 5 6 8)
theorem t199705_ok : checkTreeNode 11 72 13 [4,1,0,11,7,2,6,12,10,3] [] [] t199705 = true := by
  decide +kernel
def t199704 : CertTree := (.conflictDup 1 3 8 10)
theorem t199704_ok : checkTreeNode 11 72 13 [4,1,12,11,7,2,6,0,10,3] [] [] t199704 = true := by
  decide +kernel
def t199703 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199703_ok : checkTreeNode 11 72 13 [4,1,0,11,7,2,6,0,10,3] [12] [] t199703 = true := by
  decide +kernel
def t199702 : CertTree := (.conflictDup 3 6 7 9)
theorem t199702_ok : checkTreeNode 11 72 13 [4,1,0,12,7,2,6,10,11,3] [] [] t199702 = true := by
  decide +kernel
def t199701 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t199701_ok : checkTreeNode 11 72 13 [4,1,12,0,7,2,6,10,11,3] [] [] t199701 = true := by
  decide +kernel
def t199700 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199700_ok : checkTreeNode 11 72 13 [4,1,0,0,7,2,6,10,11,3] [12] [] t199700 = true := by
  decide +kernel
def t199699 : CertTree := (.branch false t216158 [(2,t216159)])
theorem t199699_ok : checkTreeNode 11 72 13 [4,1,0,10,7,2,6,12,11,3] [] [] t199699 = true := by
  dsimp only [t199699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216158_ok,t216159_ok]
  decide +kernel
def t199698 : CertTree := (.conflictDup 0 3 3 5)
theorem t199698_ok : checkTreeNode 11 72 13 [4,1,12,10,7,2,6,0,11,3] [] [] t199698 = true := by
  decide +kernel
def t199697 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199697_ok : checkTreeNode 11 72 13 [4,1,0,10,7,2,6,0,11,3] [12] [] t199697 = true := by
  decide +kernel
def t199696 : CertTree := (.branch false t216155 [(4,t216156),(7,t216157)])
theorem t199696_ok : checkTreeNode 11 72 13 [4,1,10,7,0,2,6,0,9,3] [] [] t199696 = true := by
  dsimp only [t199696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216155_ok,t216156_ok,t216157_ok]
  decide +kernel
def t199695 : CertTree := (.conflictDup 3 6 6 8)
theorem t199695_ok : checkTreeNode 11 72 13 [4,1,0,7,9,2,6,12,10,3] [] [] t199695 = true := by
  decide +kernel
def t199694 : CertTree := (.conflictDup 1 3 8 10)
theorem t199694_ok : checkTreeNode 11 72 13 [4,1,12,7,9,2,6,0,10,3] [] [] t199694 = true := by
  decide +kernel
def t199693 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199693_ok : checkTreeNode 11 72 13 [4,1,0,7,9,2,6,0,10,3] [12] [] t199693 = true := by
  decide +kernel
def t172528 : CertTree := (.conflictDup 5 7 7 9)
theorem t172528_ok : checkTreeNode 11 72 12 [4,1,0,0,8,2,11,7,6,3] [] [] t172528 = true := by
  decide +kernel
def t172527 : CertTree := (.branch false t199740 [(2,t199741),(6,t199742)])
theorem t172527_ok : checkTreeNode 11 72 12 [4,1,0,11,8,2,0,7,6,3] [] [] t172527 = true := by
  dsimp only [t172527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199740_ok,t199741_ok,t199742_ok]
  decide +kernel
def t172526 : CertTree := (.conflictDup 0 3 7 10)
theorem t172526_ok : checkTreeNode 11 72 12 [4,1,11,0,8,2,0,7,6,3] [] [] t172526 = true := by
  decide +kernel
def t172525 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t172525_ok : checkTreeNode 11 72 12 [4,1,0,0,8,2,0,7,6,3] [11] [] t172525 = true := by
  decide +kernel
def t172524 : CertTree := (.conflictDup 4 6 7 9)
theorem t172524_ok : checkTreeNode 11 72 12 [4,1,0,8,11,2,10,7,6,3] [] [] t172524 = true := by
  decide +kernel
def t172523 : CertTree := (.conflictDup 0 3 7 10)
theorem t172523_ok : checkTreeNode 11 72 12 [4,1,11,8,0,2,10,7,6,3] [] [] t172523 = true := by
  decide +kernel
def t172522 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172522_ok : checkTreeNode 11 72 12 [4,1,0,8,0,2,10,7,6,3] [11] [] t172522 = true := by
  decide +kernel
def t172521 : CertTree := (.conflictDup 5 7 7 9)
theorem t172521_ok : checkTreeNode 11 72 12 [4,1,0,8,10,2,11,7,6,3] [] [] t172521 = true := by
  decide +kernel
def t172520 : CertTree := (.conflictDup 0 3 7 10)
theorem t172520_ok : checkTreeNode 11 72 12 [4,1,11,8,10,2,0,7,6,3] [] [] t172520 = true := by
  decide +kernel
def t172519 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t172519_ok : checkTreeNode 11 72 12 [4,1,0,8,10,2,0,7,6,3] [11] [] t172519 = true := by
  decide +kernel
def t172518 : CertTree := (.branch false t199737 [(4,t199738),(6,t199739)])
theorem t172518_ok : checkTreeNode 11 72 12 [4,1,10,8,0,2,0,7,6,3] [] [] t172518 = true := by
  dsimp only [t172518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199737_ok,t199738_ok,t199739_ok]
  decide +kernel
def t172517 : CertTree := (.conflictDup 3 5 6 8)
theorem t172517_ok : checkTreeNode 11 72 12 [4,1,0,7,11,2,10,8,6,3] [] [] t172517 = true := by
  decide +kernel
def t172516 : CertTree := (.conflictDup 2 4 6 8)
theorem t172516_ok : checkTreeNode 11 72 12 [4,1,11,7,0,2,10,8,6,3] [] [] t172516 = true := by
  decide +kernel
def t172515 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172515_ok : checkTreeNode 11 72 12 [4,1,0,7,0,2,10,8,6,3] [11] [] t172515 = true := by
  decide +kernel
def t172514 : CertTree := (.branch false t199734 [(2,t199735),(4,t199736)])
theorem t172514_ok : checkTreeNode 11 72 12 [4,1,0,7,0,2,8,11,6,3] [] [] t172514 = true := by
  dsimp only [t172514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199734_ok,t199735_ok,t199736_ok]
  decide +kernel
def t172513 : CertTree := (.branch false t199731 [(2,t199732),(7,t199733)])
theorem t172513_ok : checkTreeNode 11 72 12 [4,1,0,7,11,2,8,0,6,3] [] [] t172513 = true := by
  dsimp only [t172513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199731_ok,t199732_ok,t199733_ok]
  decide +kernel
def t172512 : CertTree := (.advance 1 3 t199730)
theorem t172512_ok : checkTreeNode 11 72 12 [4,1,11,7,0,2,8,0,6,3] [] [] t172512 = true := by
  dsimp only [t172512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199730_ok]
  decide +kernel
def t172511 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t172511_ok : checkTreeNode 11 72 12 [4,1,0,7,0,2,8,0,6,3] [11] [] t172511 = true := by
  decide +kernel
def t172510 : CertTree := (.conflictDup 3 6 7 9)
theorem t172510_ok : checkTreeNode 11 72 12 [4,1,0,7,8,2,0,11,6,3] [] [] t172510 = true := by
  decide +kernel
def t172509 : CertTree := (.branch false t199727 [(2,t199728),(7,t199729)])
theorem t172509_ok : checkTreeNode 11 72 12 [4,1,0,7,8,2,11,0,6,3] [] [] t172509 = true := by
  dsimp only [t172509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199727_ok,t199728_ok,t199729_ok]
  decide +kernel
def t172508 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t172508_ok : checkTreeNode 11 72 12 [4,1,11,7,8,2,0,0,6,3] [] [] t172508 = true := by
  decide +kernel
def t172507 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t172507_ok : checkTreeNode 11 72 12 [4,1,0,7,8,2,0,0,6,3] [11] [] t172507 = true := by
  decide +kernel
def t172506 : CertTree := (.branch false t199724 [(2,t199725),(6,t199726)])
theorem t172506_ok : checkTreeNode 11 72 12 [4,1,0,8,9,2,0,6,7,3] [] [] t172506 = true := by
  dsimp only [t172506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199724_ok,t199725_ok,t199726_ok]
  decide +kernel
def t172505 : CertTree := (.conflictDup 4 7 7 9)
theorem t172505_ok : checkTreeNode 11 72 12 [4,1,0,0,8,2,7,6,11,3] [] [] t172505 = true := by
  decide +kernel
def t172504 : CertTree := (.dual 10005 [(556,p 0x15292814938a498524a34618830c2),(1111,p 0x2a52501c318818c2)] [])
theorem t172504_ok : checkTreeNode 11 72 12 [4,1,0,11,8,2,7,6,0,3] [] [] t172504 = true := by
  decide +kernel
def t172503 : CertTree := (.dual 4 [(1,p 0xa4a43108),(1,p 0xa4a42108)] [])
theorem t172503_ok : checkTreeNode 11 72 12 [4,1,11,0,8,2,7,6,0,3] [] [] t172503 = true := by
  decide +kernel
def t172502 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t172502_ok : checkTreeNode 11 72 12 [4,1,0,0,8,2,7,6,0,3] [11] [] t172502 = true := by
  decide +kernel
def t172501 : CertTree := (.conflictDup 3 6 7 10)
theorem t172501_ok : checkTreeNode 11 72 12 [4,1,0,8,10,2,7,6,11,3] [] [] t172501 = true := by
  decide +kernel
def t172500 : CertTree := (.conflictDup 2 4 4 7)
theorem t172500_ok : checkTreeNode 11 72 12 [4,1,11,8,10,2,7,6,0,3] [] [] t172500 = true := by
  decide +kernel
def t172499 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172499_ok : checkTreeNode 11 72 12 [4,1,0,8,10,2,7,6,0,3] [11] [] t172499 = true := by
  decide +kernel
def t172498 : CertTree := (.conflictDup 6 8 8 10)
theorem t172498_ok : checkTreeNode 11 72 12 [4,1,0,0,7,2,8,6,11,3] [] [] t172498 = true := by
  decide +kernel
def t172497 : CertTree := (.dual 10005 [(556,p 0x15292814938a498524a34618830c2),(1111,p 0x2a52501c318818c2)] [])
theorem t172497_ok : checkTreeNode 11 72 12 [4,1,0,11,7,2,8,6,0,3] [] [] t172497 = true := by
  decide +kernel
def t172496 : CertTree := (.conflictDup 0 3 5 8)
theorem t172496_ok : checkTreeNode 11 72 12 [4,1,11,0,7,2,8,6,0,3] [] [] t172496 = true := by
  decide +kernel
def t172495 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t172495_ok : checkTreeNode 11 72 12 [4,1,0,0,7,2,8,6,0,3] [11] [] t172495 = true := by
  decide +kernel
def t172494 : CertTree := (.conflictDup 5 7 8 10)
theorem t172494_ok : checkTreeNode 11 72 12 [4,1,0,8,7,2,11,6,10,3] [] [] t172494 = true := by
  decide +kernel
def t172493 : CertTree := (.conflictDup 2 4 7 10)
theorem t172493_ok : checkTreeNode 11 72 12 [4,1,11,8,7,2,0,6,10,3] [] [] t172493 = true := by
  decide +kernel
def t172492 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172492_ok : checkTreeNode 11 72 12 [4,1,0,8,7,2,0,6,10,3] [11] [] t172492 = true := by
  decide +kernel
def t172491 : CertTree := (.conflictDup 3 6 7 9)
theorem t172491_ok : checkTreeNode 11 72 12 [4,1,0,8,7,2,10,6,11,3] [] [] t172491 = true := by
  decide +kernel
def t172490 : CertTree := (.conflictDup 0 3 6 8)
theorem t172490_ok : checkTreeNode 11 72 12 [4,1,11,8,7,2,10,6,0,3] [] [] t172490 = true := by
  decide +kernel
def t172489 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172489_ok : checkTreeNode 11 72 12 [4,1,0,8,7,2,10,6,0,3] [11] [] t172489 = true := by
  decide +kernel
def t172488 : CertTree := (.advance 0 3 t199723)
theorem t172488_ok : checkTreeNode 11 72 12 [4,1,7,0,9,2,0,6,10,3] [] [] t172488 = true := by
  dsimp only [t172488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199723_ok]
  decide +kernel
def t172487 : CertTree := (.branch false t199719 [(2,t199720),(3,t199721),(7,t199722)])
theorem t172487_ok : checkTreeNode 11 72 12 [4,1,0,0,9,2,6,0,7,3] [] [] t172487 = true := by
  dsimp only [t172487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199719_ok,t199720_ok,t199721_ok,t199722_ok]
  decide +kernel
def t172486 : CertTree := (.branch false t199716 [(2,t199717),(4,t199718)])
theorem t172486_ok : checkTreeNode 11 72 12 [4,1,0,9,0,2,6,11,7,3] [] [] t172486 = true := by
  dsimp only [t172486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199716_ok,t199717_ok,t199718_ok]
  decide +kernel
def t172485 : CertTree := (.branch false t199713 [(2,t199714),(7,t199715)])
theorem t172485_ok : checkTreeNode 11 72 12 [4,1,0,9,11,2,6,0,7,3] [] [] t172485 = true := by
  dsimp only [t172485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199713_ok,t199714_ok,t199715_ok]
  decide +kernel
def t172484 : CertTree := (.advance 1 3 t199712)
theorem t172484_ok : checkTreeNode 11 72 12 [4,1,11,9,0,2,6,0,7,3] [] [] t172484 = true := by
  dsimp only [t172484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199712_ok]
  decide +kernel
def t172483 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t172483_ok : checkTreeNode 11 72 12 [4,1,0,9,0,2,6,0,7,3] [11] [] t172483 = true := by
  decide +kernel
def t172482 : CertTree := (.branch false t199709 [(2,t199710),(8,t199711)])
theorem t172482_ok : checkTreeNode 11 72 12 [4,1,0,10,9,2,6,7,0,3] [] [] t172482 = true := by
  dsimp only [t172482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199709_ok,t199710_ok,t199711_ok]
  decide +kernel
def t172481 : CertTree := (.conflictDup 3 6 7 10)
theorem t172481_ok : checkTreeNode 11 72 12 [4,1,0,9,10,2,6,7,11,3] [] [] t172481 = true := by
  decide +kernel
def t172480 : CertTree := (.conflictDup 0 4 4 8)
theorem t172480_ok : checkTreeNode 11 72 12 [4,1,11,9,10,2,6,7,0,3] [] [] t172480 = true := by
  decide +kernel
def t172479 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172479_ok : checkTreeNode 11 72 12 [4,1,0,9,10,2,6,7,0,3] [11] [] t172479 = true := by
  decide +kernel
def t172478 : CertTree := (.branch false t199706 [(2,t199707),(3,t199708)])
theorem t172478_ok : checkTreeNode 11 72 12 [4,1,0,0,7,2,6,11,10,3] [] [] t172478 = true := by
  dsimp only [t172478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199706_ok,t199707_ok,t199708_ok]
  decide +kernel
def t172477 : CertTree := (.branch false t199703 [(2,t199704),(7,t199705)])
theorem t172477_ok : checkTreeNode 11 72 12 [4,1,0,11,7,2,6,0,10,3] [] [] t172477 = true := by
  dsimp only [t172477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199703_ok,t199704_ok,t199705_ok]
  decide +kernel
def t172476 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t172476_ok : checkTreeNode 11 72 12 [4,1,11,0,7,2,6,0,10,3] [] [] t172476 = true := by
  decide +kernel
def t172475 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t172475_ok : checkTreeNode 11 72 12 [4,1,0,0,7,2,6,0,10,3] [11] [] t172475 = true := by
  decide +kernel
def t172474 : CertTree := (.branch false t199700 [(2,t199701),(3,t199702)])
theorem t172474_ok : checkTreeNode 11 72 12 [4,1,0,0,7,2,6,10,11,3] [] [] t172474 = true := by
  dsimp only [t172474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199700_ok,t199701_ok,t199702_ok]
  decide +kernel
def t172473 : CertTree := (.conflictDup 3 5 5 8)
theorem t172473_ok : checkTreeNode 11 72 12 [4,1,0,11,7,2,6,10,0,3] [] [] t172473 = true := by
  decide +kernel
def t172472 : CertTree := (.conflictDup 0 3 6 8)
theorem t172472_ok : checkTreeNode 11 72 12 [4,1,11,0,7,2,6,10,0,3] [] [] t172472 = true := by
  decide +kernel
def t172471 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t172471_ok : checkTreeNode 11 72 12 [4,1,0,0,7,2,6,10,0,3] [11] [] t172471 = true := by
  decide +kernel
def t172470 : CertTree := (.branch false t199697 [(2,t199698),(7,t199699)])
theorem t172470_ok : checkTreeNode 11 72 12 [4,1,0,10,7,2,6,0,11,3] [] [] t172470 = true := by
  dsimp only [t172470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199697_ok,t199698_ok,t199699_ok]
  decide +kernel
def t172469 : CertTree := (.conflictDup 3 5 6 8)
theorem t172469_ok : checkTreeNode 11 72 12 [4,1,0,10,7,2,6,11,0,3] [] [] t172469 = true := by
  decide +kernel
def t172468 : CertTree := (.dual 9 [(1,p 0x2aa928388418420a),(2,p 0x2a4210)] [])
theorem t172468_ok : checkTreeNode 11 72 12 [4,1,11,10,7,2,6,0,0,3] [] [] t172468 = true := by
  decide +kernel
def t172467 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t172467_ok : checkTreeNode 11 72 12 [4,1,0,10,7,2,6,0,0,3] [11] [] t172467 = true := by
  decide +kernel
def t172466 : CertTree := (.conflictDup 4 7 7 9)
theorem t172466_ok : checkTreeNode 11 72 12 [4,1,0,7,11,2,6,10,9,3] [] [] t172466 = true := by
  decide +kernel
def t172465 : CertTree := (.conflictDup 1 3 8 10)
theorem t172465_ok : checkTreeNode 11 72 12 [4,1,11,7,0,2,6,10,9,3] [] [] t172465 = true := by
  decide +kernel
def t172464 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172464_ok : checkTreeNode 11 72 12 [4,1,0,7,0,2,6,10,9,3] [11] [] t172464 = true := by
  decide +kernel
def t172463 : CertTree := (.advance 8 10 t199696)
theorem t172463_ok : checkTreeNode 11 72 12 [4,1,10,7,0,2,6,0,9,3] [] [] t172463 = true := by
  dsimp only [t172463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199696_ok]
  decide +kernel
def t172462 : CertTree := (.conflictDup 4 6 8 10)
theorem t172462_ok : checkTreeNode 11 72 12 [4,1,0,7,11,2,6,9,10,3] [] [] t172462 = true := by
  decide +kernel
def t172461 : CertTree := (.conflictDup 1 4 7 9)
theorem t172461_ok : checkTreeNode 11 72 12 [4,1,11,7,0,2,6,9,10,3] [] [] t172461 = true := by
  decide +kernel
def t172460 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172460_ok : checkTreeNode 11 72 12 [4,1,0,7,0,2,6,9,10,3] [11] [] t172460 = true := by
  decide +kernel
def t172459 : CertTree := (.branch false t199693 [(2,t199694),(7,t199695)])
theorem t172459_ok : checkTreeNode 11 72 12 [4,1,0,7,9,2,6,0,10,3] [] [] t172459 = true := by
  dsimp only [t172459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199693_ok,t199694_ok,t199695_ok]
  decide +kernel
def t172458 : CertTree := (.conflictDup 0 3 8 10)
theorem t172458_ok : checkTreeNode 11 72 12 [4,1,9,7,0,2,6,0,11,3] [] [] t172458 = true := by
  decide +kernel
def t172457 : CertTree := (.conflictDup 1 4 6 8)
theorem t172457_ok : checkTreeNode 11 72 12 [4,1,9,7,0,2,6,11,0,3] [] [] t172457 = true := by
  decide +kernel
def t172456 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t172456_ok : checkTreeNode 11 72 12 [4,1,9,7,11,2,6,0,0,3] [] [] t172456 = true := by
  decide +kernel
def t172455 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t172455_ok : checkTreeNode 11 72 12 [4,1,9,7,0,2,6,0,0,3] [11] [] t172455 = true := by
  decide +kernel
def t137414 : CertTree := (.branch false t172525 [(2,t172526),(3,t172527),(6,t172528)])
theorem t137414_ok : checkTreeNode 11 72 11 [4,1,0,0,8,2,0,7,6,3] [] [] t137414 = true := by
  dsimp only [t137414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172525_ok,t172526_ok,t172527_ok,t172528_ok]
  decide +kernel
def t137413 : CertTree := (.branch false t172522 [(2,t172523),(4,t172524)])
theorem t137413_ok : checkTreeNode 11 72 11 [4,1,0,8,0,2,10,7,6,3] [] [] t137413 = true := by
  dsimp only [t137413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172522_ok,t172523_ok,t172524_ok]
  decide +kernel
def t137412 : CertTree := (.branch false t172519 [(2,t172520),(6,t172521)])
theorem t137412_ok : checkTreeNode 11 72 11 [4,1,0,8,10,2,0,7,6,3] [] [] t137412 = true := by
  dsimp only [t137412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172519_ok,t172520_ok,t172521_ok]
  decide +kernel
def t137411 : CertTree := (.advance 1 3 t172518)
theorem t137411_ok : checkTreeNode 11 72 11 [4,1,10,8,0,2,0,7,6,3] [] [] t137411 = true := by
  dsimp only [t137411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172518_ok]
  decide +kernel
def t137410 : CertTree := (.dual 16 [(1,p 0x1524e61e314824418820c2),(2,p 0x1120e61a314824418818c2)] [])
theorem t137410_ok : checkTreeNode 11 72 11 [4,1,0,8,0,2,0,7,6,3] [10] [] t137410 = true := by
  decide +kernel
def t137409 : CertTree := (.branch false t172515 [(2,t172516),(4,t172517)])
theorem t137409_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,10,8,6,3] [] [] t137409 = true := by
  dsimp only [t137409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172515_ok,t172516_ok,t172517_ok]
  decide +kernel
def t137408 : CertTree := (.conflictDup 3 5 7 10)
theorem t137408_ok : checkTreeNode 11 72 11 [4,1,0,7,10,2,0,8,6,3] [] [] t137408 = true := by
  decide +kernel
def t137407 : CertTree := (.conflictDup 2 4 7 10)
theorem t137407_ok : checkTreeNode 11 72 11 [4,1,10,7,0,2,0,8,6,3] [] [] t137407 = true := by
  decide +kernel
def t137406 : CertTree := (.dual 16 [(1,p 0x1524e61e314824418820c2),(2,p 0x1120e61a314824418818c2)] [])
theorem t137406_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,0,8,6,3] [10] [] t137406 = true := by
  decide +kernel
def t137405 : CertTree := (.branch false t172511 [(2,t172512),(4,t172513),(7,t172514)])
theorem t137405_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,8,0,6,3] [] [] t137405 = true := by
  dsimp only [t137405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172511_ok,t172512_ok,t172513_ok,t172514_ok]
  decide +kernel
def t137404 : CertTree := (.branch false t172507 [(2,t172508),(6,t172509),(7,t172510)])
theorem t137404_ok : checkTreeNode 11 72 11 [4,1,0,7,8,2,0,0,6,3] [] [] t137404 = true := by
  dsimp only [t137404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172507_ok,t172508_ok,t172509_ok,t172510_ok]
  decide +kernel
def t137403 : CertTree := (.advance 4 6 t172506)
theorem t137403_ok : checkTreeNode 11 72 11 [4,1,0,8,9,2,0,6,7,3] [] [] t137403 = true := by
  dsimp only [t137403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172506_ok]
  decide +kernel
def t137402 : CertTree := (.branch false t172502 [(2,t172503),(3,t172504),(8,t172505)])
theorem t137402_ok : checkTreeNode 11 72 11 [4,1,0,0,8,2,7,6,0,3] [] [] t137402 = true := by
  dsimp only [t137402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172502_ok,t172503_ok,t172504_ok,t172505_ok]
  decide +kernel
def t137401 : CertTree := (.conflictDup 6 8 8 10)
theorem t137401_ok : checkTreeNode 11 72 11 [4,1,0,8,0,2,7,6,10,3] [] [] t137401 = true := by
  decide +kernel
def t137400 : CertTree := (.branch false t172499 [(2,t172500),(8,t172501)])
theorem t137400_ok : checkTreeNode 11 72 11 [4,1,0,8,10,2,7,6,0,3] [] [] t137400 = true := by
  dsimp only [t137400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172499_ok,t172500_ok,t172501_ok]
  decide +kernel
def t137399 : CertTree := (.conflictDup 0 3 5 8)
theorem t137399_ok : checkTreeNode 11 72 11 [4,1,10,8,0,2,7,6,0,3] [] [] t137399 = true := by
  decide +kernel
def t137398 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137398_ok : checkTreeNode 11 72 11 [4,1,0,8,0,2,7,6,0,3] [10] [] t137398 = true := by
  decide +kernel
def t137397 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t137397_ok : checkTreeNode 11 72 11 [4,1,0,0,7,2,10,6,8,3] [] [] t137397 = true := by
  decide +kernel
def t137396 : CertTree := (.conflictDup 3 5 7 10)
theorem t137396_ok : checkTreeNode 11 72 11 [4,1,0,10,7,2,0,6,8,3] [] [] t137396 = true := by
  decide +kernel
def t137395 : CertTree := (.conflictDup 1 3 8 10)
theorem t137395_ok : checkTreeNode 11 72 11 [4,1,10,0,7,2,0,6,8,3] [] [] t137395 = true := by
  decide +kernel
def t137394 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137394_ok : checkTreeNode 11 72 11 [4,1,0,0,7,2,0,6,8,3] [10] [] t137394 = true := by
  decide +kernel
def t137393 : CertTree := (.branch false t172495 [(2,t172496),(3,t172497),(8,t172498)])
theorem t137393_ok : checkTreeNode 11 72 11 [4,1,0,0,7,2,8,6,0,3] [] [] t137393 = true := by
  dsimp only [t137393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172495_ok,t172496_ok,t172497_ok,t172498_ok]
  decide +kernel
def t137392 : CertTree := (.branch false t172492 [(2,t172493),(6,t172494)])
theorem t137392_ok : checkTreeNode 11 72 11 [4,1,0,8,7,2,0,6,10,3] [] [] t137392 = true := by
  dsimp only [t137392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172492_ok,t172493_ok,t172494_ok]
  decide +kernel
def t137391 : CertTree := (.branch false t172489 [(2,t172490),(8,t172491)])
theorem t137391_ok : checkTreeNode 11 72 11 [4,1,0,8,7,2,10,6,0,3] [] [] t137391 = true := by
  dsimp only [t137391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172489_ok,t172490_ok,t172491_ok]
  decide +kernel
def t137390 : CertTree := (.conflictDup 0 3 3 5)
theorem t137390_ok : checkTreeNode 11 72 11 [4,1,10,8,7,2,0,6,0,3] [] [] t137390 = true := by
  decide +kernel
def t137389 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t137389_ok : checkTreeNode 11 72 11 [4,1,0,8,7,2,0,6,0,3] [10] [] t137389 = true := by
  decide +kernel
def t137388 : CertTree := (.dual 10000 [(3333,p 0x6922106),(3334,p 0x162108)] [])
theorem t137388_ok : checkTreeNode 11 72 11 [4,1,7,0,0,2,9,6,10,3] [] [] t137388 = true := by
  decide +kernel
def t137387 : CertTree := (.conflictDup 0 3 4 6)
theorem t137387_ok : checkTreeNode 11 72 11 [4,1,7,0,10,2,9,6,0,3] [] [] t137387 = true := by
  decide +kernel
def t137386 : CertTree := (.conflictDup 2 4 5 8)
theorem t137386_ok : checkTreeNode 11 72 11 [4,1,7,10,0,2,9,6,0,3] [] [] t137386 = true := by
  decide +kernel
def t137385 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t137385_ok : checkTreeNode 11 72 11 [4,1,7,0,0,2,9,6,0,3] [10] [] t137385 = true := by
  decide +kernel
def t137384 : CertTree := (.advance 4 6 t172488)
theorem t137384_ok : checkTreeNode 11 72 11 [4,1,7,0,9,2,0,6,10,3] [] [] t137384 = true := by
  dsimp only [t137384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172488_ok]
  decide +kernel
def t137383 : CertTree := (.conflictDup 0 3 5 7)
theorem t137383_ok : checkTreeNode 11 72 11 [4,1,7,0,9,2,10,6,0,3] [] [] t137383 = true := by
  decide +kernel
def t137382 : CertTree := (.dual 10 [(2,p 0x2a525044839839ca),(1,p 0x5252)] [])
theorem t137382_ok : checkTreeNode 11 72 11 [4,1,7,10,9,2,0,6,0,3] [] [] t137382 = true := by
  decide +kernel
def t137381 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t137381_ok : checkTreeNode 11 72 11 [4,1,7,0,9,2,0,6,0,3] [10] [] t137381 = true := by
  decide +kernel
def t137380 : CertTree := (.advance 4 6 t172487)
theorem t137380_ok : checkTreeNode 11 72 11 [4,1,0,0,9,2,6,0,7,3] [] [] t137380 = true := by
  dsimp only [t137380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172487_ok]
  decide +kernel
def t137379 : CertTree := (.branch false t172483 [(2,t172484),(4,t172485),(7,t172486)])
theorem t137379_ok : checkTreeNode 11 72 11 [4,1,0,9,0,2,6,0,7,3] [] [] t137379 = true := by
  dsimp only [t137379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172483_ok,t172484_ok,t172485_ok,t172486_ok]
  decide +kernel
def t137378 : CertTree := (.conflictDup 6 8 8 10)
theorem t137378_ok : checkTreeNode 11 72 11 [4,1,0,0,9,2,6,7,10,3] [] [] t137378 = true := by
  decide +kernel
def t137377 : CertTree := (.advance 4 6 t172482)
theorem t137377_ok : checkTreeNode 11 72 11 [4,1,0,10,9,2,6,7,0,3] [] [] t137377 = true := by
  dsimp only [t137377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172482_ok]
  decide +kernel
def t137376 : CertTree := (.conflictDup 0 3 5 8)
theorem t137376_ok : checkTreeNode 11 72 11 [4,1,10,0,9,2,6,7,0,3] [] [] t137376 = true := by
  decide +kernel
def t137375 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t137375_ok : checkTreeNode 11 72 11 [4,1,0,0,9,2,6,7,0,3] [10] [] t137375 = true := by
  decide +kernel
def t137374 : CertTree := (.conflictDup 6 8 8 10)
theorem t137374_ok : checkTreeNode 11 72 11 [4,1,0,9,0,2,6,7,10,3] [] [] t137374 = true := by
  decide +kernel
def t137373 : CertTree := (.branch false t172479 [(2,t172480),(8,t172481)])
theorem t137373_ok : checkTreeNode 11 72 11 [4,1,0,9,10,2,6,7,0,3] [] [] t137373 = true := by
  dsimp only [t137373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172479_ok,t172480_ok,t172481_ok]
  decide +kernel
def t137372 : CertTree := (.conflictDup 0 3 5 8)
theorem t137372_ok : checkTreeNode 11 72 11 [4,1,10,9,0,2,6,7,0,3] [] [] t137372 = true := by
  decide +kernel
def t137371 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137371_ok : checkTreeNode 11 72 11 [4,1,0,9,0,2,6,7,0,3] [10] [] t137371 = true := by
  decide +kernel
def t137370 : CertTree := (.branch false t172475 [(2,t172476),(3,t172477),(7,t172478)])
theorem t137370_ok : checkTreeNode 11 72 11 [4,1,0,0,7,2,6,0,10,3] [] [] t137370 = true := by
  dsimp only [t137370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172475_ok,t172476_ok,t172477_ok,t172478_ok]
  decide +kernel
def t137369 : CertTree := (.branch false t172471 [(2,t172472),(3,t172473),(8,t172474)])
theorem t137369_ok : checkTreeNode 11 72 11 [4,1,0,0,7,2,6,10,0,3] [] [] t137369 = true := by
  dsimp only [t137369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172471_ok,t172472_ok,t172473_ok,t172474_ok]
  decide +kernel
def t137368 : CertTree := (.branch false t172467 [(2,t172468),(7,t172469),(8,t172470)])
theorem t137368_ok : checkTreeNode 11 72 11 [4,1,0,10,7,2,6,0,0,3] [] [] t137368 = true := by
  dsimp only [t137368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172467_ok,t172468_ok,t172469_ok,t172470_ok]
  decide +kernel
def t137367 : CertTree := (.conflictDup 0 3 4 7)
theorem t137367_ok : checkTreeNode 11 72 11 [4,1,10,0,7,2,6,0,0,3] [] [] t137367 = true := by
  decide +kernel
def t137366 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t137366_ok : checkTreeNode 11 72 11 [4,1,0,0,7,2,6,0,0,3] [10] [] t137366 = true := by
  decide +kernel
def t137365 : CertTree := (.branch false t172464 [(2,t172465),(4,t172466)])
theorem t137365_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,6,10,9,3] [] [] t137365 = true := by
  dsimp only [t137365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172464_ok,t172465_ok,t172466_ok]
  decide +kernel
def t137364 : CertTree := (.conflictDup 4 6 8 10)
theorem t137364_ok : checkTreeNode 11 72 11 [4,1,0,7,10,2,6,0,9,3] [] [] t137364 = true := by
  decide +kernel
def t137363 : CertTree := (.advance 1 3 t172463)
theorem t137363_ok : checkTreeNode 11 72 11 [4,1,10,7,0,2,6,0,9,3] [] [] t137363 = true := by
  dsimp only [t137363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172463_ok]
  decide +kernel
def t137362 : CertTree := (.dual 9999 [(1333,p 0x2a520e21061e314824418820c2),(667,p 0x8420294a1c318818c2)] [])
theorem t137362_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,6,0,9,3] [10] [] t137362 = true := by
  decide +kernel
def t137361 : CertTree := (.branch false t172460 [(2,t172461),(4,t172462)])
theorem t137361_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,6,9,10,3] [] [] t137361 = true := by
  dsimp only [t137361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172460_ok,t172461_ok,t172462_ok]
  decide +kernel
def t137360 : CertTree := (.conflictDup 3 5 5 8)
theorem t137360_ok : checkTreeNode 11 72 11 [4,1,0,7,10,2,6,9,0,3] [] [] t137360 = true := by
  decide +kernel
def t137359 : CertTree := (.conflictDup 0 3 6 8)
theorem t137359_ok : checkTreeNode 11 72 11 [4,1,10,7,0,2,6,9,0,3] [] [] t137359 = true := by
  decide +kernel
def t137358 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137358_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,6,9,0,3] [10] [] t137358 = true := by
  decide +kernel
def t137357 : CertTree := (.advance 4 6 t172459)
theorem t137357_ok : checkTreeNode 11 72 11 [4,1,0,7,9,2,6,0,10,3] [] [] t137357 = true := by
  dsimp only [t137357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172459_ok]
  decide +kernel
def t137356 : CertTree := (.conflictDup 3 5 6 8)
theorem t137356_ok : checkTreeNode 11 72 11 [4,1,0,7,9,2,6,10,0,3] [] [] t137356 = true := by
  decide +kernel
def t137355 : CertTree := (.conflictDup 2 4 4 7)
theorem t137355_ok : checkTreeNode 11 72 11 [4,1,10,7,9,2,6,0,0,3] [] [] t137355 = true := by
  decide +kernel
def t137354 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137354_ok : checkTreeNode 11 72 11 [4,1,0,7,9,2,6,0,0,3] [10] [] t137354 = true := by
  decide +kernel
def t137353 : CertTree := (.branch false t172455 [(4,t172456),(7,t172457),(8,t172458)])
theorem t137353_ok : checkTreeNode 11 72 11 [4,1,9,7,0,2,6,0,0,3] [] [] t137353 = true := by
  dsimp only [t137353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172455_ok,t172456_ok,t172457_ok,t172458_ok]
  decide +kernel
def t98546 : CertTree := (.advance 4 6 t137414)
theorem t98546_ok : checkTreeNode 11 72 10 [4,1,0,0,8,2,0,7,6,3] [] [] t98546 = true := by
  dsimp only [t98546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137414_ok]
  decide +kernel
def t98545 : CertTree := (.branch false t137410 [(2,t137411),(4,t137412),(6,t137413)])
theorem t98545_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,0,7,6,3] [] [] t98545 = true := by
  dsimp only [t98545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137410_ok,t137411_ok,t137412_ok,t137413_ok]
  decide +kernel
def t98544 : CertTree := (.branch false t137406 [(2,t137407),(4,t137408),(6,t137409)])
theorem t98544_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,0,8,6,3] [] [] t98544 = true := by
  dsimp only [t98544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137406_ok,t137407_ok,t137408_ok,t137409_ok]
  decide +kernel
def t98543 : CertTree := (.advance 5 7 t137405)
theorem t98543_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,8,0,6,3] [] [] t98543 = true := by
  dsimp only [t98543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137405_ok]
  decide +kernel
def t98542 : CertTree := (.advance 4 6 t137404)
theorem t98542_ok : checkTreeNode 11 72 10 [4,1,0,7,8,2,0,0,6,3] [] [] t98542 = true := by
  dsimp only [t98542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137404_ok]
  decide +kernel
def t98541 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t98541_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,9,6,7,3] [] [] t98541 = true := by
  decide +kernel
def t98540 : CertTree := (.advance 8 10 t137403)
theorem t98540_ok : checkTreeNode 11 72 10 [4,1,0,8,9,2,0,6,7,3] [] [] t98540 = true := by
  dsimp only [t98540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137403_ok]
  decide +kernel
def t98539 : CertTree := (.conflictDup 1 3 8 10)
theorem t98539_ok : checkTreeNode 11 72 10 [4,1,9,8,0,2,0,6,7,3] [] [] t98539 = true := by
  decide +kernel
def t98538 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98538_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,0,6,7,3] [9] [] t98538 = true := by
  decide +kernel
def t98537 : CertTree := (.advance 4 6 t137402)
theorem t98537_ok : checkTreeNode 11 72 10 [4,1,0,0,8,2,7,6,0,3] [] [] t98537 = true := by
  dsimp only [t98537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137402_ok]
  decide +kernel
def t98536 : CertTree := (.branch false t137398 [(2,t137399),(4,t137400),(8,t137401)])
theorem t98536_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,7,6,0,3] [] [] t98536 = true := by
  dsimp only [t98536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137398_ok,t137399_ok,t137400_ok,t137401_ok]
  decide +kernel
def t98535 : CertTree := (.branch false t137394 [(2,t137395),(3,t137396),(6,t137397)])
theorem t98535_ok : checkTreeNode 11 72 10 [4,1,0,0,7,2,0,6,8,3] [] [] t98535 = true := by
  dsimp only [t98535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137394_ok,t137395_ok,t137396_ok,t137397_ok]
  decide +kernel
def t98534 : CertTree := (.advance 5 7 t137393)
theorem t98534_ok : checkTreeNode 11 72 10 [4,1,0,0,7,2,8,6,0,3] [] [] t98534 = true := by
  dsimp only [t98534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137393_ok]
  decide +kernel
def t98533 : CertTree := (.branch false t137389 [(2,t137390),(6,t137391),(8,t137392)])
theorem t98533_ok : checkTreeNode 11 72 10 [4,1,0,8,7,2,0,6,0,3] [] [] t98533 = true := by
  dsimp only [t98533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137389_ok,t137390_ok,t137391_ok,t137392_ok]
  decide +kernel
def t98532 : CertTree := (.conflictDup 5 7 8 10)
theorem t98532_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,9,6,8,3] [] [] t98532 = true := by
  decide +kernel
def t98531 : CertTree := (.conflictDup 4 6 8 10)
theorem t98531_ok : checkTreeNode 11 72 10 [4,1,0,7,9,2,0,6,8,3] [] [] t98531 = true := by
  decide +kernel
def t98530 : CertTree := (.conflictDup 1 4 7 10)
theorem t98530_ok : checkTreeNode 11 72 10 [4,1,9,7,0,2,0,6,8,3] [] [] t98530 = true := by
  decide +kernel
def t98529 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98529_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,0,6,8,3] [9] [] t98529 = true := by
  decide +kernel
def t98528 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98528_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,8,6,9,3] [] [] t98528 = true := by
  decide +kernel
def t98527 : CertTree := (.conflictDup 3 5 5 8)
theorem t98527_ok : checkTreeNode 11 72 10 [4,1,0,7,9,2,8,6,0,3] [] [] t98527 = true := by
  decide +kernel
def t98526 : CertTree := (.conflictDup 0 3 6 8)
theorem t98526_ok : checkTreeNode 11 72 10 [4,1,9,7,0,2,8,6,0,3] [] [] t98526 = true := by
  decide +kernel
def t98525 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98525_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,8,6,0,3] [9] [] t98525 = true := by
  decide +kernel
def t98524 : CertTree := (.conflictDup 3 5 7 9)
theorem t98524_ok : checkTreeNode 11 72 10 [4,1,0,7,8,2,0,6,9,3] [] [] t98524 = true := by
  decide +kernel
def t98523 : CertTree := (.conflictDup 3 5 6 8)
theorem t98523_ok : checkTreeNode 11 72 10 [4,1,0,7,8,2,9,6,0,3] [] [] t98523 = true := by
  decide +kernel
def t98522 : CertTree := (.conflictDup 1 3 4 6)
theorem t98522_ok : checkTreeNode 11 72 10 [4,1,9,7,8,2,0,6,0,3] [] [] t98522 = true := by
  decide +kernel
def t98521 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98521_ok : checkTreeNode 11 72 10 [4,1,0,7,8,2,0,6,0,3] [9] [] t98521 = true := by
  decide +kernel
def t98520 : CertTree := (.conflictDup 0 3 8 10)
theorem t98520_ok : checkTreeNode 11 72 10 [4,1,7,0,0,2,0,6,9,3] [] [] t98520 = true := by
  decide +kernel
def t98519 : CertTree := (.branch false t137385 [(3,t137386),(4,t137387),(8,t137388)])
theorem t98519_ok : checkTreeNode 11 72 10 [4,1,7,0,0,2,9,6,0,3] [] [] t98519 = true := by
  dsimp only [t98519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137385_ok,t137386_ok,t137387_ok,t137388_ok]
  decide +kernel
def t98518 : CertTree := (.branch false t137381 [(3,t137382),(6,t137383),(8,t137384)])
theorem t98518_ok : checkTreeNode 11 72 10 [4,1,7,0,9,2,0,6,0,3] [] [] t98518 = true := by
  dsimp only [t98518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137381_ok,t137382_ok,t137383_ok,t137384_ok]
  decide +kernel
def t98517 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t98517_ok : checkTreeNode 11 72 10 [4,1,7,9,0,2,0,6,0,3] [] [] t98517 = true := by
  decide +kernel
def t98516 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98516_ok : checkTreeNode 11 72 10 [4,1,7,0,0,2,0,6,0,3] [9] [] t98516 = true := by
  decide +kernel
def t98515 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t98515_ok : checkTreeNode 11 72 10 [4,1,0,0,0,2,6,9,7,3] [] [] t98515 = true := by
  decide +kernel
def t98514 : CertTree := (.advance 8 10 t137380)
theorem t98514_ok : checkTreeNode 11 72 10 [4,1,0,0,9,2,6,0,7,3] [] [] t98514 = true := by
  dsimp only [t98514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137380_ok]
  decide +kernel
def t98513 : CertTree := (.advance 8 10 t137379)
theorem t98513_ok : checkTreeNode 11 72 10 [4,1,0,9,0,2,6,0,7,3] [] [] t98513 = true := by
  dsimp only [t98513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137379_ok]
  decide +kernel
def t98512 : CertTree := (.conflictDup 1 3 8 10)
theorem t98512_ok : checkTreeNode 11 72 10 [4,1,9,0,0,2,6,0,7,3] [] [] t98512 = true := by
  decide +kernel
def t98511 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98511_ok : checkTreeNode 11 72 10 [4,1,0,0,0,2,6,0,7,3] [9] [] t98511 = true := by
  decide +kernel
def t98510 : CertTree := (.dual 10002 [(952,p 0x44f24418820c2),(477,p 0x3cd24418820c2),(476,p 0x3491c318818c2)] [])
theorem t98510_ok : checkTreeNode 11 72 10 [4,1,0,0,0,2,6,7,9,3] [] [] t98510 = true := by
  decide +kernel
def t98509 : CertTree := (.branch false t137375 [(2,t137376),(3,t137377),(8,t137378)])
theorem t98509_ok : checkTreeNode 11 72 10 [4,1,0,0,9,2,6,7,0,3] [] [] t98509 = true := by
  dsimp only [t98509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137375_ok,t137376_ok,t137377_ok,t137378_ok]
  decide +kernel
def t98508 : CertTree := (.branch false t137371 [(2,t137372),(4,t137373),(8,t137374)])
theorem t98508_ok : checkTreeNode 11 72 10 [4,1,0,9,0,2,6,7,0,3] [] [] t98508 = true := by
  dsimp only [t98508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137371_ok,t137372_ok,t137373_ok,t137374_ok]
  decide +kernel
def t98507 : CertTree := (.dual 4 [(1,p 0xa92940d24420c2104),(1,p 0x25291a2108)] [])
theorem t98507_ok : checkTreeNode 11 72 10 [4,1,9,0,0,2,6,7,0,3] [] [] t98507 = true := by
  decide +kernel
def t98506 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t98506_ok : checkTreeNode 11 72 10 [4,1,0,0,0,2,6,7,0,3] [9] [] t98506 = true := by
  decide +kernel
def t98505 : CertTree := (.branch false t137366 [(2,t137367),(3,t137368),(7,t137369),(8,t137370)])
theorem t98505_ok : checkTreeNode 11 72 10 [4,1,0,0,7,2,6,0,0,3] [] [] t98505 = true := by
  dsimp only [t98505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137366_ok,t137367_ok,t137368_ok,t137369_ok,t137370_ok]
  decide +kernel
def t98504 : CertTree := (.branch false t137362 [(2,t137363),(4,t137364),(7,t137365)])
theorem t98504_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,6,0,9,3] [] [] t98504 = true := by
  dsimp only [t98504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137362_ok,t137363_ok,t137364_ok,t137365_ok]
  decide +kernel
def t98503 : CertTree := (.branch false t137358 [(2,t137359),(4,t137360),(8,t137361)])
theorem t98503_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,6,9,0,3] [] [] t98503 = true := by
  dsimp only [t98503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137358_ok,t137359_ok,t137360_ok,t137361_ok]
  decide +kernel
def t98502 : CertTree := (.branch false t137354 [(2,t137355),(7,t137356),(8,t137357)])
theorem t98502_ok : checkTreeNode 11 72 10 [4,1,0,7,9,2,6,0,0,3] [] [] t98502 = true := by
  dsimp only [t98502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137354_ok,t137355_ok,t137356_ok,t137357_ok]
  decide +kernel
def t98501 : CertTree := (.advance 1 3 t137353)
theorem t98501_ok : checkTreeNode 11 72 10 [4,1,9,7,0,2,6,0,0,3] [] [] t98501 = true := by
  dsimp only [t98501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137353_ok]
  decide +kernel
def t98500 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98500_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,6,0,0,3] [9] [] t98500 = true := by
  decide +kernel
def t60572 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60572_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,8,7,6,3] [] [] t60572 = true := by
  decide +kernel
def t60571 : CertTree := (.advance 8 10 t98546)
theorem t60571_ok : checkTreeNode 11 72 9 [4,1,0,0,8,2,0,7,6,3] [] [] t60571 = true := by
  dsimp only [t60571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98546_ok]
  decide +kernel
def t60570 : CertTree := (.advance 8 10 t98545)
theorem t60570_ok : checkTreeNode 11 72 9 [4,1,0,8,0,2,0,7,6,3] [] [] t60570 = true := by
  dsimp only [t60570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98545_ok]
  decide +kernel
def t60569 : CertTree := (.conflictDup 1 3 8 10)
theorem t60569_ok : checkTreeNode 11 72 9 [4,1,8,0,0,2,0,7,6,3] [] [] t60569 = true := by
  decide +kernel
def t60568 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60568_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,0,7,6,3] [8] [] t60568 = true := by
  decide +kernel
def t60567 : CertTree := (.advance 8 10 t98544)
theorem t60567_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,8,6,3] [] [] t60567 = true := by
  dsimp only [t60567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98544_ok]
  decide +kernel
def t60566 : CertTree := (.advance 8 10 t98543)
theorem t60566_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,8,0,6,3] [] [] t60566 = true := by
  dsimp only [t60566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98543_ok]
  decide +kernel
def t60565 : CertTree := (.advance 8 10 t98542)
theorem t60565_ok : checkTreeNode 11 72 9 [4,1,0,7,8,2,0,0,6,3] [] [] t60565 = true := by
  dsimp only [t60565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98542_ok]
  decide +kernel
def t60564 : CertTree := (.conflictDup 1 3 8 10)
theorem t60564_ok : checkTreeNode 11 72 9 [4,1,8,7,0,2,0,0,6,3] [] [] t60564 = true := by
  decide +kernel
def t60563 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60563_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,0,6,3] [8] [] t60563 = true := by
  decide +kernel
def t60562 : CertTree := (.conflictDup 5 7 8 10)
theorem t60562_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,8,6,7,3] [] [] t60562 = true := by
  decide +kernel
def t60561 : CertTree := (.conflictDup 4 6 8 10)
theorem t60561_ok : checkTreeNode 11 72 9 [4,1,0,0,8,2,0,6,7,3] [] [] t60561 = true := by
  decide +kernel
def t60560 : CertTree := (.branch false t98538 [(2,t98539),(4,t98540),(6,t98541)])
theorem t60560_ok : checkTreeNode 11 72 9 [4,1,0,8,0,2,0,6,7,3] [] [] t60560 = true := by
  dsimp only [t60560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98538_ok,t98539_ok,t98540_ok,t98541_ok]
  decide +kernel
def t60559 : CertTree := (.conflictDup 0 3 7 9)
theorem t60559_ok : checkTreeNode 11 72 9 [4,1,8,0,0,2,0,6,7,3] [] [] t60559 = true := by
  decide +kernel
def t60558 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60558_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,0,6,7,3] [8] [] t60558 = true := by
  decide +kernel
def t60557 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60557_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,7,6,8,3] [] [] t60557 = true := by
  decide +kernel
def t60556 : CertTree := (.advance 5 7 t98537)
theorem t60556_ok : checkTreeNode 11 72 9 [4,1,0,0,8,2,7,6,0,3] [] [] t60556 = true := by
  dsimp only [t60556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98537_ok]
  decide +kernel
def t60555 : CertTree := (.advance 5 7 t98536)
theorem t60555_ok : checkTreeNode 11 72 9 [4,1,0,8,0,2,7,6,0,3] [] [] t60555 = true := by
  dsimp only [t60555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98536_ok]
  decide +kernel
def t60554 : CertTree := (.conflictDup 0 3 6 8)
theorem t60554_ok : checkTreeNode 11 72 9 [4,1,8,0,0,2,7,6,0,3] [] [] t60554 = true := by
  decide +kernel
def t60553 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t60553_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,7,6,0,3] [8] [] t60553 = true := by
  decide +kernel
def t60552 : CertTree := (.advance 4 6 t98535)
theorem t60552_ok : checkTreeNode 11 72 9 [4,1,0,0,7,2,0,6,8,3] [] [] t60552 = true := by
  dsimp only [t60552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98535_ok]
  decide +kernel
def t60551 : CertTree := (.advance 4 6 t98534)
theorem t60551_ok : checkTreeNode 11 72 9 [4,1,0,0,7,2,8,6,0,3] [] [] t60551 = true := by
  dsimp only [t60551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98534_ok]
  decide +kernel
def t60550 : CertTree := (.advance 4 6 t98533)
theorem t60550_ok : checkTreeNode 11 72 9 [4,1,0,8,7,2,0,6,0,3] [] [] t60550 = true := by
  dsimp only [t60550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98533_ok]
  decide +kernel
def t60549 : CertTree := (.conflictDup 1 3 4 6)
theorem t60549_ok : checkTreeNode 11 72 9 [4,1,8,0,7,2,0,6,0,3] [] [] t60549 = true := by
  decide +kernel
def t60548 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60548_ok : checkTreeNode 11 72 9 [4,1,0,0,7,2,0,6,0,3] [8] [] t60548 = true := by
  decide +kernel
def t60547 : CertTree := (.branch false t98529 [(2,t98530),(4,t98531),(6,t98532)])
theorem t60547_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,6,8,3] [] [] t60547 = true := by
  dsimp only [t60547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98529_ok,t98530_ok,t98531_ok,t98532_ok]
  decide +kernel
def t60546 : CertTree := (.branch false t98525 [(2,t98526),(4,t98527),(8,t98528)])
theorem t60546_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,8,6,0,3] [] [] t60546 = true := by
  dsimp only [t60546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98525_ok,t98526_ok,t98527_ok,t98528_ok]
  decide +kernel
def t60545 : CertTree := (.branch false t98521 [(2,t98522),(6,t98523),(8,t98524)])
theorem t60545_ok : checkTreeNode 11 72 9 [4,1,0,7,8,2,0,6,0,3] [] [] t60545 = true := by
  dsimp only [t60545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98521_ok,t98522_ok,t98523_ok,t98524_ok]
  decide +kernel
def t60544 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t60544_ok : checkTreeNode 11 72 9 [4,1,8,7,0,2,0,6,0,3] [] [] t60544 = true := by
  decide +kernel
def t60543 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60543_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,6,0,3] [8] [] t60543 = true := by
  decide +kernel
def t60542 : CertTree := (.branch false t98516 [(3,t98517),(4,t98518),(6,t98519),(8,t98520)])
theorem t60542_ok : checkTreeNode 11 72 9 [4,1,7,0,0,2,0,6,0,3] [] [] t60542 = true := by
  dsimp only [t60542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98516_ok,t98517_ok,t98518_ok,t98519_ok,t98520_ok]
  decide +kernel
def t60541 : CertTree := (.branch false t98511 [(2,t98512),(3,t98513),(4,t98514),(7,t98515)])
theorem t60541_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,6,0,7,3] [] [] t60541 = true := by
  dsimp only [t60541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98511_ok,t98512_ok,t98513_ok,t98514_ok,t98515_ok]
  decide +kernel
def t60540 : CertTree := (.branch false t98506 [(2,t98507),(3,t98508),(4,t98509),(8,t98510)])
theorem t60540_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,6,7,0,3] [] [] t60540 = true := by
  dsimp only [t60540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98506_ok,t98507_ok,t98508_ok,t98509_ok,t98510_ok]
  decide +kernel
def t60539 : CertTree := (.advance 4 6 t98505)
theorem t60539_ok : checkTreeNode 11 72 9 [4,1,0,0,7,2,6,0,0,3] [] [] t60539 = true := by
  dsimp only [t60539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98505_ok]
  decide +kernel
def t60538 : CertTree := (.branch false t98500 [(2,t98501),(4,t98502),(7,t98503),(8,t98504)])
theorem t60538_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,6,0,0,3] [] [] t60538 = true := by
  dsimp only [t60538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98500_ok,t98501_ok,t98502_ok,t98503_ok,t98504_ok]
  decide +kernel
def t30885 : CertTree := (.branch false t60568 [(2,t60569),(3,t60570),(4,t60571),(6,t60572)])
theorem t30885_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,7,6,3] [] [] t30885 = true := by
  dsimp only [t30885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60568_ok,t60569_ok,t60570_ok,t60571_ok,t60572_ok]
  decide +kernel
def t30884 : CertTree := (.conflictDup 5 7 8 10)
theorem t30884_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,7,0,6,3] [] [] t30884 = true := by
  decide +kernel
def t30883 : CertTree := (.conflictDup 4 6 8 10)
theorem t30883_ok : checkTreeNode 11 72 8 [4,1,0,0,7,2,0,0,6,3] [] [] t30883 = true := by
  decide +kernel
def t30882 : CertTree := (.branch false t60563 [(2,t60564),(4,t60565),(6,t60566),(7,t60567)])
theorem t30882_ok : checkTreeNode 11 72 8 [4,1,0,7,0,2,0,0,6,3] [] [] t30882 = true := by
  dsimp only [t30882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60563_ok,t60564_ok,t60565_ok,t60566_ok,t60567_ok]
  decide +kernel
def t30881 : CertTree := (.dual 4 [(1,p 0x2678e730d24420c2104),(1,p 0x44f1ce61a2108),(1,p 0x4210)] [])
theorem t30881_ok : checkTreeNode 11 72 8 [4,1,7,0,0,2,0,0,6,3] [] [] t30881 = true := by
  decide +kernel
def t30880 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t30880_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,0,6,3] [7] [] t30880 = true := by
  decide +kernel
def t30879 : CertTree := (.branch false t60558 [(2,t60559),(3,t60560),(4,t60561),(6,t60562)])
theorem t30879_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,6,7,3] [] [] t30879 = true := by
  dsimp only [t30879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60558_ok,t60559_ok,t60560_ok,t60561_ok,t60562_ok]
  decide +kernel
def t30878 : CertTree := (.branch false t60553 [(2,t60554),(3,t60555),(4,t60556),(8,t60557)])
theorem t30878_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,7,6,0,3] [] [] t30878 = true := by
  dsimp only [t30878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60553_ok,t60554_ok,t60555_ok,t60556_ok,t60557_ok]
  decide +kernel
def t30877 : CertTree := (.branch false t60548 [(2,t60549),(3,t60550),(6,t60551),(8,t60552)])
theorem t30877_ok : checkTreeNode 11 72 8 [4,1,0,0,7,2,0,6,0,3] [] [] t30877 = true := by
  dsimp only [t30877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60548_ok,t60549_ok,t60550_ok,t60551_ok,t60552_ok]
  decide +kernel
def t30876 : CertTree := (.branch false t60543 [(2,t60544),(4,t60545),(6,t60546),(8,t60547)])
theorem t30876_ok : checkTreeNode 11 72 8 [4,1,0,7,0,2,0,6,0,3] [] [] t30876 = true := by
  dsimp only [t30876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60543_ok,t60544_ok,t60545_ok,t60546_ok,t60547_ok]
  decide +kernel
def t30875 : CertTree := (.advance 1 3 t60542)
theorem t30875_ok : checkTreeNode 11 72 8 [4,1,7,0,0,2,0,6,0,3] [] [] t30875 = true := by
  dsimp only [t30875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60542_ok]
  decide +kernel
def t30874 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t30874_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,6,0,3] [7] [] t30874 = true := by
  decide +kernel
def t30873 : CertTree := (.advance 5 7 t60541)
theorem t30873_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,6,0,7,3] [] [] t30873 = true := by
  dsimp only [t30873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60541_ok]
  decide +kernel
def t30872 : CertTree := (.advance 5 7 t60540)
theorem t30872_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,6,7,0,3] [] [] t30872 = true := by
  dsimp only [t30872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60540_ok]
  decide +kernel
def t30871 : CertTree := (.advance 5 7 t60539)
theorem t30871_ok : checkTreeNode 11 72 8 [4,1,0,0,7,2,6,0,0,3] [] [] t30871 = true := by
  dsimp only [t30871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60539_ok]
  decide +kernel
def t30870 : CertTree := (.advance 5 7 t60538)
theorem t30870_ok : checkTreeNode 11 72 8 [4,1,0,7,0,2,6,0,0,3] [] [] t30870 = true := by
  dsimp only [t30870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60538_ok]
  decide +kernel
def t30869 : CertTree := (.conflictDup 1 3 5 7)
theorem t30869_ok : checkTreeNode 11 72 8 [4,1,7,0,0,2,6,0,0,3] [] [] t30869 = true := by
  decide +kernel
def t30868 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t30868_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,6,0,0,3] [7] [] t30868 = true := by
  decide +kernel
def t12934 : CertTree := (.dual 30 [(1,p 0x2aa94839544f34518828c2),(2,p 0x2aa9483913cd2c418820c2),(2,p 0xa94840f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t12934_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,2,0,0,5] [6] [] t12934 = true := by
  decide +kernel
def t12851 : CertTree := (.branch false t30880 [(2,t30881),(3,t30882),(4,t30883),(6,t30884),(7,t30885)])
theorem t12851_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,0,6,3] [] [] t12851 = true := by
  dsimp only [t12851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30880_ok,t30881_ok,t30882_ok,t30883_ok,t30884_ok,t30885_ok]
  decide +kernel
def t12850 : CertTree := (.branch false t30874 [(2,t30875),(3,t30876),(4,t30877),(6,t30878),(8,t30879)])
theorem t12850_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,6,0,3] [] [] t12850 = true := by
  dsimp only [t12850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30874_ok,t30875_ok,t30876_ok,t30877_ok,t30878_ok,t30879_ok]
  decide +kernel
def t12849 : CertTree := (.branch false t30868 [(2,t30869),(3,t30870),(4,t30871),(7,t30872),(8,t30873)])
theorem t12849_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,6,0,0,3] [] [] t12849 = true := by
  dsimp only [t12849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30868_ok,t30869_ok,t30870_ok,t30871_ok,t30872_ok,t30873_ok]
  decide +kernel
end Pure11L72
