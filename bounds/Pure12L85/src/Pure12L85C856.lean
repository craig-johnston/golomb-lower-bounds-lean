import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209874 : CertTree := (.conflictDup 6 8 8 11)
theorem t209874_ok : checkTreeNode 12 85 16 [1,9,0,6,8,4,7,13,15,3,2] [] [] t209874 = true := by
  decide +kernel
def t209873 : CertTree := (.conflictDup 1 3 5 8)
theorem t209873_ok : checkTreeNode 12 85 16 [1,9,15,6,8,4,7,13,0,3,2] [] [] t209873 = true := by
  decide +kernel
def t209872 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209872_ok : checkTreeNode 12 85 16 [1,9,0,6,8,4,7,13,0,3,2] [15] [] t209872 = true := by
  decide +kernel
def t209871 : CertTree := (.conflictDup 3 7 7 9)
theorem t209871_ok : checkTreeNode 12 85 16 [1,8,0,6,7,4,10,12,15,3,2] [] [] t209871 = true := by
  decide +kernel
def t209870 : CertTree := (.conflictDup 2 4 4 7)
theorem t209870_ok : checkTreeNode 12 85 16 [1,8,15,6,7,4,10,12,0,3,2] [] [] t209870 = true := by
  decide +kernel
def t209869 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209869_ok : checkTreeNode 12 85 16 [1,8,0,6,7,4,10,12,0,3,2] [15] [] t209869 = true := by
  decide +kernel
def t206760 : CertTree := (.branch false t209872 [(2,t209873),(8,t209874)])
theorem t206760_ok : checkTreeNode 12 85 15 [1,9,0,6,8,4,7,13,0,3,2] [] [] t206760 = true := by
  dsimp only [t206760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209872_ok,t209873_ok,t209874_ok]
  decide +kernel
def t206759 : CertTree := (.conflictDup 4 7 7 10)
theorem t206759_ok : checkTreeNode 12 85 15 [1,8,0,6,14,4,7,12,10,3,2] [] [] t206759 = true := by
  decide +kernel
def t206758 : CertTree := (.conflictDup 1 3 7 9)
theorem t206758_ok : checkTreeNode 12 85 15 [1,8,14,6,0,4,7,12,10,3,2] [] [] t206758 = true := by
  decide +kernel
def t206757 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206757_ok : checkTreeNode 12 85 15 [1,8,0,6,0,4,7,12,10,3,2] [14] [] t206757 = true := by
  decide +kernel
def t206756 : CertTree := (.conflictDup 3 7 7 11)
theorem t206756_ok : checkTreeNode 12 85 15 [1,8,0,6,12,4,7,14,10,3,2] [] [] t206756 = true := by
  decide +kernel
def t206755 : CertTree := (.conflictDup 0 3 4 7)
theorem t206755_ok : checkTreeNode 12 85 15 [1,8,14,6,12,4,7,0,10,3,2] [] [] t206755 = true := by
  decide +kernel
def t206754 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206754_ok : checkTreeNode 12 85 15 [1,8,0,6,12,4,7,0,10,3,2] [14] [] t206754 = true := by
  decide +kernel
def t206753 : CertTree := (.conflictDup 0 4 7 10)
theorem t206753_ok : checkTreeNode 12 85 15 [1,8,12,6,0,4,7,14,10,3,2] [] [] t206753 = true := by
  decide +kernel
def t206752 : CertTree := (.conflictDup 2 4 4 6)
theorem t206752_ok : checkTreeNode 12 85 15 [1,8,12,6,14,4,7,0,10,3,2] [] [] t206752 = true := by
  decide +kernel
def t206751 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206751_ok : checkTreeNode 12 85 15 [1,8,12,6,0,4,7,0,10,3,2] [14] [] t206751 = true := by
  decide +kernel
def t206750 : CertTree := (.conflictDup 3 6 8 10)
theorem t206750_ok : checkTreeNode 12 85 15 [1,9,0,6,7,4,12,8,14,3,2] [] [] t206750 = true := by
  decide +kernel
def t206749 : CertTree := (.conflictDup 2 4 6 8)
theorem t206749_ok : checkTreeNode 12 85 15 [1,9,14,6,7,4,12,8,0,3,2] [] [] t206749 = true := by
  decide +kernel
def t206748 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206748_ok : checkTreeNode 12 85 15 [1,9,0,6,7,4,12,8,0,3,2] [14] [] t206748 = true := by
  decide +kernel
def t206747 : CertTree := (.conflictDup 3 6 8 10)
theorem t206747_ok : checkTreeNode 12 85 15 [1,9,12,6,7,4,0,8,14,3,2] [] [] t206747 = true := by
  decide +kernel
def t206746 : CertTree := (.conflictDup 0 3 6 8)
theorem t206746_ok : checkTreeNode 12 85 15 [1,9,12,6,7,4,14,8,0,3,2] [] [] t206746 = true := by
  decide +kernel
def t206745 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206745_ok : checkTreeNode 12 85 15 [1,9,12,6,7,4,0,8,0,3,2] [14] [] t206745 = true := by
  decide +kernel
def t206744 : CertTree := (.conflictDup 3 6 8 10)
theorem t206744_ok : checkTreeNode 12 85 15 [1,8,0,6,7,4,12,10,14,3,2] [] [] t206744 = true := by
  decide +kernel
def t206743 : CertTree := (.conflictDup 1 3 6 8)
theorem t206743_ok : checkTreeNode 12 85 15 [1,8,14,6,7,4,12,10,0,3,2] [] [] t206743 = true := by
  decide +kernel
def t206742 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206742_ok : checkTreeNode 12 85 15 [1,8,0,6,7,4,12,10,0,3,2] [14] [] t206742 = true := by
  decide +kernel
def t206741 : CertTree := (.branch false t209869 [(2,t209870),(8,t209871)])
theorem t206741_ok : checkTreeNode 12 85 15 [1,8,0,6,7,4,10,12,0,3,2] [] [] t206741 = true := by
  dsimp only [t206741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209869_ok,t209870_ok,t209871_ok]
  decide +kernel
def t197759 : CertTree := (.conflictDup 3 5 8 11)
theorem t197759_ok : checkTreeNode 12 85 14 [1,9,0,6,12,4,7,8,13,3,2] [] [] t197759 = true := by
  decide +kernel
def t197758 : CertTree := (.conflictDup 2 4 5 8)
theorem t197758_ok : checkTreeNode 12 85 14 [1,9,13,6,12,4,7,8,0,3,2] [] [] t197758 = true := by
  decide +kernel
def t197757 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197757_ok : checkTreeNode 12 85 14 [1,9,0,6,12,4,7,8,0,3,2] [13] [] t197757 = true := by
  decide +kernel
def t197756 : CertTree := (.conflictDup 2 4 8 11)
theorem t197756_ok : checkTreeNode 12 85 14 [1,9,12,6,0,4,7,8,13,3,2] [] [] t197756 = true := by
  decide +kernel
def t197755 : CertTree := (.conflictDup 3 5 5 8)
theorem t197755_ok : checkTreeNode 12 85 14 [1,9,12,6,13,4,7,8,0,3,2] [] [] t197755 = true := by
  decide +kernel
def t197754 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197754_ok : checkTreeNode 12 85 14 [1,9,12,6,0,4,7,8,0,3,2] [13] [] t197754 = true := by
  decide +kernel
def t197753 : CertTree := (.conflictDup 3 6 8 11)
theorem t197753_ok : checkTreeNode 12 85 14 [1,9,0,6,8,4,7,0,13,3,2] [] [] t197753 = true := by
  decide +kernel
def t197752 : CertTree := (.advance 3 5 t206760)
theorem t197752_ok : checkTreeNode 12 85 14 [1,9,0,6,8,4,7,13,0,3,2] [] [] t197752 = true := by
  dsimp only [t197752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206760_ok]
  decide +kernel
def t197751 : CertTree := (.conflictDup 2 4 4 7)
theorem t197751_ok : checkTreeNode 12 85 14 [1,9,13,6,8,4,7,0,0,3,2] [] [] t197751 = true := by
  decide +kernel
def t197750 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t197750_ok : checkTreeNode 12 85 14 [1,9,0,6,8,4,7,0,0,3,2] [13] [] t197750 = true := by
  decide +kernel
def t197749 : CertTree := (.branch false t206757 [(2,t206758),(4,t206759)])
theorem t197749_ok : checkTreeNode 12 85 14 [1,8,0,6,0,4,7,12,10,3,2] [] [] t197749 = true := by
  dsimp only [t197749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206757_ok,t206758_ok,t206759_ok]
  decide +kernel
def t197748 : CertTree := (.branch false t206754 [(2,t206755),(7,t206756)])
theorem t197748_ok : checkTreeNode 12 85 14 [1,8,0,6,12,4,7,0,10,3,2] [] [] t197748 = true := by
  dsimp only [t197748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206754_ok,t206755_ok,t206756_ok]
  decide +kernel
def t197747 : CertTree := (.branch false t206751 [(4,t206752),(7,t206753)])
theorem t197747_ok : checkTreeNode 12 85 14 [1,8,12,6,0,4,7,0,10,3,2] [] [] t197747 = true := by
  dsimp only [t197747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206751_ok,t206752_ok,t206753_ok]
  decide +kernel
def t197746 : CertTree := (.conflictDup 3 5 8 11)
theorem t197746_ok : checkTreeNode 12 85 14 [1,8,0,6,12,4,7,10,13,3,2] [] [] t197746 = true := by
  decide +kernel
def t197745 : CertTree := (.conflictDup 1 3 5 8)
theorem t197745_ok : checkTreeNode 12 85 14 [1,8,13,6,12,4,7,10,0,3,2] [] [] t197745 = true := by
  decide +kernel
def t197744 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197744_ok : checkTreeNode 12 85 14 [1,8,0,6,12,4,7,10,0,3,2] [13] [] t197744 = true := by
  decide +kernel
def t197743 : CertTree := (.conflictDup 3 6 6 8)
theorem t197743_ok : checkTreeNode 12 85 14 [1,8,0,6,10,4,7,13,12,3,2] [] [] t197743 = true := by
  decide +kernel
def t197742 : CertTree := (.conflictDup 1 3 4 7)
theorem t197742_ok : checkTreeNode 12 85 14 [1,8,13,6,10,4,7,0,12,3,2] [] [] t197742 = true := by
  decide +kernel
def t197741 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197741_ok : checkTreeNode 12 85 14 [1,8,0,6,10,4,7,0,12,3,2] [13] [] t197741 = true := by
  decide +kernel
def t197740 : CertTree := (.conflictDup 3 5 8 10)
theorem t197740_ok : checkTreeNode 12 85 14 [1,8,0,6,10,4,7,12,13,3,2] [] [] t197740 = true := by
  decide +kernel
def t197739 : CertTree := (.conflictDup 2 4 6 8)
theorem t197739_ok : checkTreeNode 12 85 14 [1,8,13,6,10,4,7,12,0,3,2] [] [] t197739 = true := by
  decide +kernel
def t197738 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197738_ok : checkTreeNode 12 85 14 [1,8,0,6,10,4,7,12,0,3,2] [13] [] t197738 = true := by
  decide +kernel
def t197737 : CertTree := (.conflictDup 0 4 7 9)
theorem t197737_ok : checkTreeNode 12 85 14 [1,8,10,6,0,4,7,13,12,3,2] [] [] t197737 = true := by
  decide +kernel
def t197736 : CertTree := (.conflictDup 4 6 8 11)
theorem t197736_ok : checkTreeNode 12 85 14 [1,8,10,6,13,4,7,0,12,3,2] [] [] t197736 = true := by
  decide +kernel
def t197735 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t197735_ok : checkTreeNode 12 85 14 [1,8,10,6,0,4,7,0,12,3,2] [13] [] t197735 = true := by
  decide +kernel
def t197734 : CertTree := (.branch false t206748 [(2,t206749),(8,t206750)])
theorem t197734_ok : checkTreeNode 12 85 14 [1,9,0,6,7,4,12,8,0,3,2] [] [] t197734 = true := by
  dsimp only [t197734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206748_ok,t206749_ok,t206750_ok]
  decide +kernel
def t197733 : CertTree := (.branch false t206745 [(6,t206746),(8,t206747)])
theorem t197733_ok : checkTreeNode 12 85 14 [1,9,12,6,7,4,0,8,0,3,2] [] [] t197733 = true := by
  dsimp only [t197733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206745_ok,t206746_ok,t206747_ok]
  decide +kernel
def t197732 : CertTree := (.branch false t206742 [(2,t206743),(8,t206744)])
theorem t197732_ok : checkTreeNode 12 85 14 [1,8,0,6,7,4,12,10,0,3,2] [] [] t197732 = true := by
  dsimp only [t197732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206742_ok,t206743_ok,t206744_ok]
  decide +kernel
def t197731 : CertTree := (.advance 5 7 t206741)
theorem t197731_ok : checkTreeNode 12 85 14 [1,8,0,6,7,4,10,12,0,3,2] [] [] t197731 = true := by
  dsimp only [t197731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206741_ok]
  decide +kernel
def t197730 : CertTree := (.conflictDup 3 5 7 9)
theorem t197730_ok : checkTreeNode 12 85 14 [1,7,0,6,13,4,11,10,9,3,2] [] [] t197730 = true := by
  decide +kernel
def t197729 : CertTree := (.conflictDup 2 4 7 9)
theorem t197729_ok : checkTreeNode 12 85 14 [1,7,13,6,0,4,11,10,9,3,2] [] [] t197729 = true := by
  decide +kernel
def t197728 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197728_ok : checkTreeNode 12 85 14 [1,7,0,6,0,4,11,10,9,3,2] [13] [] t197728 = true := by
  decide +kernel
def t197727 : CertTree := (.conflictDup 3 5 5 7)
theorem t197727_ok : checkTreeNode 12 85 14 [1,7,0,6,11,4,13,10,9,3,2] [] [] t197727 = true := by
  decide +kernel
def t197726 : CertTree := (.conflictDup 2 4 7 9)
theorem t197726_ok : checkTreeNode 12 85 14 [1,7,13,6,11,4,0,10,9,3,2] [] [] t197726 = true := by
  decide +kernel
def t197725 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197725_ok : checkTreeNode 12 85 14 [1,7,0,6,11,4,0,10,9,3,2] [13] [] t197725 = true := by
  decide +kernel
def t178227 : CertTree := (.conflictDup 6 8 8 10)
theorem t178227_ok : checkTreeNode 12 85 13 [1,9,0,6,0,4,7,8,12,3,2] [] [] t178227 = true := by
  decide +kernel
def t178226 : CertTree := (.branch false t197757 [(2,t197758),(8,t197759)])
theorem t178226_ok : checkTreeNode 12 85 13 [1,9,0,6,12,4,7,8,0,3,2] [] [] t178226 = true := by
  dsimp only [t178226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197757_ok,t197758_ok,t197759_ok]
  decide +kernel
def t178225 : CertTree := (.branch false t197754 [(4,t197755),(8,t197756)])
theorem t178225_ok : checkTreeNode 12 85 13 [1,9,12,6,0,4,7,8,0,3,2] [] [] t178225 = true := by
  dsimp only [t178225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197754_ok,t197755_ok,t197756_ok]
  decide +kernel
def t178224 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178224_ok : checkTreeNode 12 85 13 [1,9,0,6,0,4,7,8,0,3,2] [12] [] t178224 = true := by
  decide +kernel
def t178223 : CertTree := (.branch false t197750 [(2,t197751),(7,t197752),(8,t197753)])
theorem t178223_ok : checkTreeNode 12 85 13 [1,9,0,6,8,4,7,0,0,3,2] [] [] t178223 = true := by
  dsimp only [t178223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197750_ok,t197751_ok,t197752_ok,t197753_ok]
  decide +kernel
def t178222 : CertTree := (.conflictDup 1 3 8 11)
theorem t178222_ok : checkTreeNode 12 85 13 [1,9,8,6,0,4,7,0,12,3,2] [] [] t178222 = true := by
  decide +kernel
def t178221 : CertTree := (.conflictDup 1 4 5 8)
theorem t178221_ok : checkTreeNode 12 85 13 [1,9,8,6,0,4,7,12,0,3,2] [] [] t178221 = true := by
  decide +kernel
def t178220 : CertTree := (.conflictDup 1 4 4 7)
theorem t178220_ok : checkTreeNode 12 85 13 [1,9,8,6,12,4,7,0,0,3,2] [] [] t178220 = true := by
  decide +kernel
def t178219 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178219_ok : checkTreeNode 12 85 13 [1,9,8,6,0,4,7,0,0,3,2] [12] [] t178219 = true := by
  decide +kernel
def t178218 : CertTree := (.advance 8 10 t197749)
theorem t178218_ok : checkTreeNode 12 85 13 [1,8,0,6,0,4,7,12,10,3,2] [] [] t178218 = true := by
  dsimp only [t178218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197749_ok]
  decide +kernel
def t178217 : CertTree := (.advance 8 10 t197748)
theorem t178217_ok : checkTreeNode 12 85 13 [1,8,0,6,12,4,7,0,10,3,2] [] [] t178217 = true := by
  dsimp only [t178217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197748_ok]
  decide +kernel
def t178216 : CertTree := (.advance 8 10 t197747)
theorem t178216_ok : checkTreeNode 12 85 13 [1,8,12,6,0,4,7,0,10,3,2] [] [] t178216 = true := by
  dsimp only [t178216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197747_ok]
  decide +kernel
def t178215 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t178215_ok : checkTreeNode 12 85 13 [1,8,0,6,0,4,7,0,10,3,2] [12] [] t178215 = true := by
  decide +kernel
def t178214 : CertTree := (.conflictDup 6 8 8 11)
theorem t178214_ok : checkTreeNode 12 85 13 [1,8,0,6,0,4,7,10,12,3,2] [] [] t178214 = true := by
  decide +kernel
def t178213 : CertTree := (.branch false t197744 [(2,t197745),(8,t197746)])
theorem t178213_ok : checkTreeNode 12 85 13 [1,8,0,6,12,4,7,10,0,3,2] [] [] t178213 = true := by
  dsimp only [t178213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197744_ok,t197745_ok,t197746_ok]
  decide +kernel
def t178212 : CertTree := (.conflictDup 0 3 5 8)
theorem t178212_ok : checkTreeNode 12 85 13 [1,8,12,6,0,4,7,10,0,3,2] [] [] t178212 = true := by
  decide +kernel
def t178211 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178211_ok : checkTreeNode 12 85 13 [1,8,0,6,0,4,7,10,0,3,2] [12] [] t178211 = true := by
  decide +kernel
def t178210 : CertTree := (.branch false t197741 [(2,t197742),(7,t197743)])
theorem t178210_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,7,0,12,3,2] [] [] t178210 = true := by
  dsimp only [t178210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197741_ok,t197742_ok,t197743_ok]
  decide +kernel
def t178209 : CertTree := (.branch false t197738 [(2,t197739),(8,t197740)])
theorem t178209_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,7,12,0,3,2] [] [] t178209 = true := by
  dsimp only [t178209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197738_ok,t197739_ok,t197740_ok]
  decide +kernel
def t178208 : CertTree := (.conflictDup 0 3 4 7)
theorem t178208_ok : checkTreeNode 12 85 13 [1,8,12,6,10,4,7,0,0,3,2] [] [] t178208 = true := by
  decide +kernel
def t178207 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178207_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,7,0,0,3,2] [12] [] t178207 = true := by
  decide +kernel
def t178206 : CertTree := (.branch false t197735 [(4,t197736),(7,t197737)])
theorem t178206_ok : checkTreeNode 12 85 13 [1,8,10,6,0,4,7,0,12,3,2] [] [] t178206 = true := by
  dsimp only [t178206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197735_ok,t197736_ok,t197737_ok]
  decide +kernel
def t178205 : CertTree := (.conflictDup 0 3 6 8)
theorem t178205_ok : checkTreeNode 12 85 13 [1,8,10,6,0,4,7,12,0,3,2] [] [] t178205 = true := by
  decide +kernel
def t178204 : CertTree := (.conflictDup 2 4 4 6)
theorem t178204_ok : checkTreeNode 12 85 13 [1,8,10,6,12,4,7,0,0,3,2] [] [] t178204 = true := by
  decide +kernel
def t178203 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178203_ok : checkTreeNode 12 85 13 [1,8,10,6,0,4,7,0,0,3,2] [12] [] t178203 = true := by
  decide +kernel
def t178202 : CertTree := (.conflictDup 3 6 8 11)
theorem t178202_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,0,8,12,3,2] [] [] t178202 = true := by
  decide +kernel
def t178201 : CertTree := (.advance 3 5 t197734)
theorem t178201_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,12,8,0,3,2] [] [] t178201 = true := by
  dsimp only [t178201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197734_ok]
  decide +kernel
def t178200 : CertTree := (.advance 3 5 t197733)
theorem t178200_ok : checkTreeNode 12 85 13 [1,9,12,6,7,4,0,8,0,3,2] [] [] t178200 = true := by
  dsimp only [t178200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197733_ok]
  decide +kernel
def t178199 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178199_ok : checkTreeNode 12 85 13 [1,9,0,6,7,4,0,8,0,3,2] [12] [] t178199 = true := by
  decide +kernel
def t178198 : CertTree := (.conflictDup 3 6 8 11)
theorem t178198_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,0,10,12,3,2] [] [] t178198 = true := by
  decide +kernel
def t178197 : CertTree := (.advance 3 5 t197732)
theorem t178197_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,12,10,0,3,2] [] [] t178197 = true := by
  dsimp only [t178197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197732_ok]
  decide +kernel
def t178196 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t178196_ok : checkTreeNode 12 85 13 [1,8,12,6,7,4,0,10,0,3,2] [] [] t178196 = true := by
  decide +kernel
def t178195 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178195_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,0,10,0,3,2] [12] [] t178195 = true := by
  decide +kernel
def t178194 : CertTree := (.conflictDup 3 6 8 11)
theorem t178194_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,10,0,12,3,2] [] [] t178194 = true := by
  decide +kernel
def t178193 : CertTree := (.advance 3 5 t197731)
theorem t178193_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,10,12,0,3,2] [] [] t178193 = true := by
  dsimp only [t178193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197731_ok]
  decide +kernel
def t178192 : CertTree := (.conflictDup 0 3 4 7)
theorem t178192_ok : checkTreeNode 12 85 13 [1,8,12,6,7,4,10,0,0,3,2] [] [] t178192 = true := by
  decide +kernel
def t178191 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178191_ok : checkTreeNode 12 85 13 [1,8,0,6,7,4,10,0,0,3,2] [12] [] t178191 = true := by
  decide +kernel
def t178190 : CertTree := (.branch false t197728 [(2,t197729),(4,t197730)])
theorem t178190_ok : checkTreeNode 12 85 13 [1,7,0,6,0,4,11,10,9,3,2] [] [] t178190 = true := by
  dsimp only [t178190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197728_ok,t197729_ok,t197730_ok]
  decide +kernel
def t178189 : CertTree := (.branch false t197725 [(2,t197726),(6,t197727)])
theorem t178189_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,0,10,9,3,2] [] [] t178189 = true := by
  dsimp only [t178189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197725_ok,t197726_ok,t197727_ok]
  decide +kernel
def t178188 : CertTree := (.conflictDup 3 5 8 11)
theorem t178188_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,10,9,12,3,2] [] [] t178188 = true := by
  decide +kernel
def t178187 : CertTree := (.conflictDup 1 3 6 8)
theorem t178187_ok : checkTreeNode 12 85 13 [1,7,12,6,11,4,10,9,0,3,2] [] [] t178187 = true := by
  decide +kernel
def t178186 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178186_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,10,9,0,3,2] [12] [] t178186 = true := by
  decide +kernel
def t178185 : CertTree := (.conflictDup 2 4 8 11)
theorem t178185_ok : checkTreeNode 12 85 13 [1,7,11,6,10,4,0,9,12,3,2] [] [] t178185 = true := by
  decide +kernel
def t178184 : CertTree := (.conflictDup 0 4 5 8)
theorem t178184_ok : checkTreeNode 12 85 13 [1,7,11,6,10,4,12,9,0,3,2] [] [] t178184 = true := by
  decide +kernel
def t178183 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178183_ok : checkTreeNode 12 85 13 [1,7,11,6,10,4,0,9,0,3,2] [12] [] t178183 = true := by
  decide +kernel
def t178182 : CertTree := (.conflictDup 4 6 8 11)
theorem t178182_ok : checkTreeNode 12 85 13 [1,7,0,6,12,4,9,10,11,3,2] [] [] t178182 = true := by
  decide +kernel
def t178181 : CertTree := (.conflictDup 0 4 7 11)
theorem t178181_ok : checkTreeNode 12 85 13 [1,7,12,6,0,4,9,10,11,3,2] [] [] t178181 = true := by
  decide +kernel
def t178180 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178180_ok : checkTreeNode 12 85 13 [1,7,0,6,0,4,9,10,11,3,2] [12] [] t178180 = true := by
  decide +kernel
def t178179 : CertTree := (.conflictDup 3 5 8 11)
theorem t178179_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,9,10,12,3,2] [] [] t178179 = true := by
  decide +kernel
def t178178 : CertTree := (.conflictDup 1 3 6 8)
theorem t178178_ok : checkTreeNode 12 85 13 [1,7,12,6,11,4,9,10,0,3,2] [] [] t178178 = true := by
  decide +kernel
def t178177 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178177_ok : checkTreeNode 12 85 13 [1,7,0,6,11,4,9,10,0,3,2] [12] [] t178177 = true := by
  decide +kernel
def t178176 : CertTree := (.conflictDup 5 7 8 11)
theorem t178176_ok : checkTreeNode 12 85 13 [1,7,0,6,9,4,12,10,11,3,2] [] [] t178176 = true := by
  decide +kernel
def t178175 : CertTree := (.conflictDup 0 4 7 11)
theorem t178175_ok : checkTreeNode 12 85 13 [1,7,12,6,9,4,0,10,11,3,2] [] [] t178175 = true := by
  decide +kernel
def t178174 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178174_ok : checkTreeNode 12 85 13 [1,7,0,6,9,4,0,10,11,3,2] [12] [] t178174 = true := by
  decide +kernel
def t178173 : CertTree := (.conflictDup 3 5 8 10)
theorem t178173_ok : checkTreeNode 12 85 13 [1,7,0,6,9,4,10,11,12,3,2] [] [] t178173 = true := by
  decide +kernel
def t178172 : CertTree := (.conflictDup 1 4 5 8)
theorem t178172_ok : checkTreeNode 12 85 13 [1,7,12,6,9,4,10,11,0,3,2] [] [] t178172 = true := by
  decide +kernel
def t178171 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178171_ok : checkTreeNode 12 85 13 [1,7,0,6,9,4,10,11,0,3,2] [12] [] t178171 = true := by
  decide +kernel
def t178170 : CertTree := (.conflictDup 0 3 8 11)
theorem t178170_ok : checkTreeNode 12 85 13 [1,7,9,6,0,4,10,11,12,3,2] [] [] t178170 = true := by
  decide +kernel
def t178169 : CertTree := (.conflictDup 1 3 4 6)
theorem t178169_ok : checkTreeNode 12 85 13 [1,7,9,6,12,4,10,11,0,3,2] [] [] t178169 = true := by
  decide +kernel
def t178168 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178168_ok : checkTreeNode 12 85 13 [1,7,9,6,0,4,10,11,0,3,2] [12] [] t178168 = true := by
  decide +kernel
def t145519 : CertTree := (.branch false t178224 [(2,t178225),(4,t178226),(8,t178227)])
theorem t145519_ok : checkTreeNode 12 85 12 [1,9,0,6,0,4,7,8,0,3,2] [] [] t145519 = true := by
  dsimp only [t145519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178224_ok,t178225_ok,t178226_ok,t178227_ok]
  decide +kernel
def t145518 : CertTree := (.advance 4 6 t178223)
theorem t145518_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,7,0,0,3,2] [] [] t145518 = true := by
  dsimp only [t145518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178223_ok]
  decide +kernel
def t145517 : CertTree := (.branch false t178219 [(4,t178220),(7,t178221),(8,t178222)])
theorem t145517_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,7,0,0,3,2] [] [] t145517 = true := by
  dsimp only [t145517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178219_ok,t178220_ok,t178221_ok,t178222_ok]
  decide +kernel
def t145516 : CertTree := (.branch false t178215 [(2,t178216),(4,t178217),(7,t178218)])
theorem t145516_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,7,0,10,3,2] [] [] t145516 = true := by
  dsimp only [t145516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178215_ok,t178216_ok,t178217_ok,t178218_ok]
  decide +kernel
def t145515 : CertTree := (.branch false t178211 [(2,t178212),(4,t178213),(8,t178214)])
theorem t145515_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,7,10,0,3,2] [] [] t145515 = true := by
  dsimp only [t145515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178211_ok,t178212_ok,t178213_ok,t178214_ok]
  decide +kernel
def t145514 : CertTree := (.branch false t178207 [(2,t178208),(7,t178209),(8,t178210)])
theorem t145514_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,7,0,0,3,2] [] [] t145514 = true := by
  dsimp only [t145514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178207_ok,t178208_ok,t178209_ok,t178210_ok]
  decide +kernel
def t145513 : CertTree := (.branch false t178203 [(4,t178204),(7,t178205),(8,t178206)])
theorem t145513_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,7,0,0,3,2] [] [] t145513 = true := by
  dsimp only [t145513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178203_ok,t178204_ok,t178205_ok,t178206_ok]
  decide +kernel
def t145512 : CertTree := (.branch false t178199 [(2,t178200),(6,t178201),(8,t178202)])
theorem t145512_ok : checkTreeNode 12 85 12 [1,9,0,6,7,4,0,8,0,3,2] [] [] t145512 = true := by
  dsimp only [t145512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178199_ok,t178200_ok,t178201_ok,t178202_ok]
  decide +kernel
def t145511 : CertTree := (.branch false t178195 [(2,t178196),(6,t178197),(8,t178198)])
theorem t145511_ok : checkTreeNode 12 85 12 [1,8,0,6,7,4,0,10,0,3,2] [] [] t145511 = true := by
  dsimp only [t145511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178195_ok,t178196_ok,t178197_ok,t178198_ok]
  decide +kernel
def t145510 : CertTree := (.branch false t178191 [(2,t178192),(7,t178193),(8,t178194)])
theorem t145510_ok : checkTreeNode 12 85 12 [1,8,0,6,7,4,10,0,0,3,2] [] [] t145510 = true := by
  dsimp only [t145510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178191_ok,t178192_ok,t178193_ok,t178194_ok]
  decide +kernel
def t145509 : CertTree := (.conflictDup 1 3 8 11)
theorem t145509_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,0,8,11,3,2] [] [] t145509 = true := by
  decide +kernel
def t145508 : CertTree := (.conflictDup 0 4 5 8)
theorem t145508_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,11,8,0,3,2] [] [] t145508 = true := by
  decide +kernel
def t145507 : CertTree := (.conflictDup 0 3 3 5)
theorem t145507_ok : checkTreeNode 12 85 12 [1,9,7,6,11,4,0,8,0,3,2] [] [] t145507 = true := by
  decide +kernel
def t145506 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145506_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,0,8,0,3,2] [11] [] t145506 = true := by
  decide +kernel
def t145505 : CertTree := (.conflictDup 1 3 8 11)
theorem t145505_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,8,0,11,3,2] [] [] t145505 = true := by
  decide +kernel
def t145504 : CertTree := (.conflictDup 0 4 5 8)
theorem t145504_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,8,11,0,3,2] [] [] t145504 = true := by
  decide +kernel
def t145503 : CertTree := (.conflictDup 0 4 4 7)
theorem t145503_ok : checkTreeNode 12 85 12 [1,9,7,6,11,4,8,0,0,3,2] [] [] t145503 = true := by
  decide +kernel
def t145502 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145502_ok : checkTreeNode 12 85 12 [1,9,7,6,0,4,8,0,0,3,2] [11] [] t145502 = true := by
  decide +kernel
def t145501 : CertTree := (.conflictDup 0 3 8 11)
theorem t145501_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,0,10,11,3,2] [] [] t145501 = true := by
  decide +kernel
def t145500 : CertTree := (.conflictDup 1 4 6 8)
theorem t145500_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,11,10,0,3,2] [] [] t145500 = true := by
  decide +kernel
def t145499 : CertTree := (.conflictDup 1 3 4 6)
theorem t145499_ok : checkTreeNode 12 85 12 [1,8,7,6,11,4,0,10,0,3,2] [] [] t145499 = true := by
  decide +kernel
def t145498 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145498_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,0,10,0,3,2] [11] [] t145498 = true := by
  decide +kernel
def t145497 : CertTree := (.conflictDup 0 3 8 11)
theorem t145497_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,10,0,11,3,2] [] [] t145497 = true := by
  decide +kernel
def t145496 : CertTree := (.conflictDup 1 4 6 8)
theorem t145496_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,10,11,0,3,2] [] [] t145496 = true := by
  decide +kernel
def t145495 : CertTree := (.conflictDup 1 3 4 6)
theorem t145495_ok : checkTreeNode 12 85 12 [1,8,7,6,11,4,10,0,0,3,2] [] [] t145495 = true := by
  decide +kernel
def t145494 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145494_ok : checkTreeNode 12 85 12 [1,8,7,6,0,4,10,0,0,3,2] [11] [] t145494 = true := by
  decide +kernel
def t145493 : CertTree := (.advance 8 10 t178190)
theorem t145493_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,11,10,9,3,2] [] [] t145493 = true := by
  dsimp only [t145493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178190_ok]
  decide +kernel
def t145492 : CertTree := (.advance 8 10 t178189)
theorem t145492_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,0,10,9,3,2] [] [] t145492 = true := by
  dsimp only [t145492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178189_ok]
  decide +kernel
def t145491 : CertTree := (.conflictDup 1 4 7 11)
theorem t145491_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,0,10,9,3,2] [] [] t145491 = true := by
  decide +kernel
def t145490 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145490_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,0,10,9,3,2] [11] [] t145490 = true := by
  decide +kernel
def t145489 : CertTree := (.conflictDup 1 4 7 10)
theorem t145489_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,0,11,9,3,2] [] [] t145489 = true := by
  decide +kernel
def t145488 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t145488_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,11,0,9,3,2] [] [] t145488 = true := by
  decide +kernel
def t145487 : CertTree := (.conflictDup 1 3 3 5)
theorem t145487_ok : checkTreeNode 12 85 12 [1,7,10,6,11,4,0,0,9,3,2] [] [] t145487 = true := by
  decide +kernel
def t145486 : CertTree := (.dual 48 [(2,p 0x2eb9273111ca40c51852882942),(1,p 0xba641cc3c62902946),(2,p 0x5d120e61e3148),(3,p 0x4511ce61a2948),(1,p 0x44739c294a)] [])
theorem t145486_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,0,0,9,3,2] [11] [] t145486 = true := by
  decide +kernel
def t145485 : CertTree := (.conflictDup 5 7 8 11)
theorem t145485_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,11,9,10,3,2] [] [] t145485 = true := by
  decide +kernel
def t145484 : CertTree := (.conflictDup 4 6 8 11)
theorem t145484_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,0,9,10,3,2] [] [] t145484 = true := by
  decide +kernel
def t145483 : CertTree := (.conflictDup 1 4 7 11)
theorem t145483_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,0,9,10,3,2] [] [] t145483 = true := by
  decide +kernel
def t145482 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145482_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,0,9,10,3,2] [11] [] t145482 = true := by
  decide +kernel
def t145481 : CertTree := (.conflictDup 5 7 8 10)
theorem t145481_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,10,9,11,3,2] [] [] t145481 = true := by
  decide +kernel
def t145480 : CertTree := (.branch false t178186 [(2,t178187),(8,t178188)])
theorem t145480_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,10,9,0,3,2] [] [] t145480 = true := by
  dsimp only [t145480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178186_ok,t178187_ok,t178188_ok]
  decide +kernel
def t145479 : CertTree := (.conflictDup 0 3 6 8)
theorem t145479_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,10,9,0,3,2] [] [] t145479 = true := by
  decide +kernel
def t145478 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145478_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,10,9,0,3,2] [11] [] t145478 = true := by
  decide +kernel
def t145477 : CertTree := (.conflictDup 3 5 8 11)
theorem t145477_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,0,9,11,3,2] [] [] t145477 = true := by
  decide +kernel
def t145476 : CertTree := (.conflictDup 3 6 6 8)
theorem t145476_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,11,9,0,3,2] [] [] t145476 = true := by
  decide +kernel
def t145475 : CertTree := (.branch false t178183 [(6,t178184),(8,t178185)])
theorem t145475_ok : checkTreeNode 12 85 12 [1,7,11,6,10,4,0,9,0,3,2] [] [] t145475 = true := by
  dsimp only [t145475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178183_ok,t178184_ok,t178185_ok]
  decide +kernel
def t145474 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145474_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,0,9,0,3,2] [11] [] t145474 = true := by
  decide +kernel
def t145473 : CertTree := (.conflictDup 2 4 8 11)
theorem t145473_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,0,9,11,3,2] [] [] t145473 = true := by
  decide +kernel
def t145472 : CertTree := (.conflictDup 0 4 5 8)
theorem t145472_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,11,9,0,3,2] [] [] t145472 = true := by
  decide +kernel
def t145471 : CertTree := (.conflictDup 1 3 3 5)
theorem t145471_ok : checkTreeNode 12 85 12 [1,7,10,6,11,4,0,9,0,3,2] [] [] t145471 = true := by
  decide +kernel
def t145470 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145470_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,0,9,0,3,2] [11] [] t145470 = true := by
  decide +kernel
def t145469 : CertTree := (.branch false t178180 [(2,t178181),(4,t178182)])
theorem t145469_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,9,10,11,3,2] [] [] t145469 = true := by
  dsimp only [t145469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178180_ok,t178181_ok,t178182_ok]
  decide +kernel
def t145468 : CertTree := (.branch false t178177 [(2,t178178),(8,t178179)])
theorem t145468_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,9,10,0,3,2] [] [] t145468 = true := by
  dsimp only [t145468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178177_ok,t178178_ok,t178179_ok]
  decide +kernel
def t145467 : CertTree := (.conflictDup 0 3 6 8)
theorem t145467_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,9,10,0,3,2] [] [] t145467 = true := by
  decide +kernel
def t145466 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145466_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,9,10,0,3,2] [11] [] t145466 = true := by
  decide +kernel
def t145465 : CertTree := (.conflictDup 3 5 8 11)
theorem t145465_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,9,0,11,3,2] [] [] t145465 = true := by
  decide +kernel
def t145464 : CertTree := (.conflictDup 3 6 6 8)
theorem t145464_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,9,11,0,3,2] [] [] t145464 = true := by
  decide +kernel
def t145463 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t145463_ok : checkTreeNode 12 85 12 [1,7,11,6,10,4,9,0,0,3,2] [] [] t145463 = true := by
  decide +kernel
def t145462 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145462_ok : checkTreeNode 12 85 12 [1,7,0,6,10,4,9,0,0,3,2] [11] [] t145462 = true := by
  decide +kernel
def t145461 : CertTree := (.conflictDup 2 4 8 11)
theorem t145461_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,9,0,11,3,2] [] [] t145461 = true := by
  decide +kernel
def t145460 : CertTree := (.conflictDup 0 4 5 8)
theorem t145460_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,9,11,0,3,2] [] [] t145460 = true := by
  decide +kernel
def t145459 : CertTree := (.conflictDup 0 4 4 7)
theorem t145459_ok : checkTreeNode 12 85 12 [1,7,10,6,11,4,9,0,0,3,2] [] [] t145459 = true := by
  decide +kernel
def t145458 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145458_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,9,0,0,3,2] [11] [] t145458 = true := by
  decide +kernel
def t145457 : CertTree := (.branch false t178174 [(2,t178175),(6,t178176)])
theorem t145457_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,0,10,11,3,2] [] [] t145457 = true := by
  dsimp only [t145457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178174_ok,t178175_ok,t178176_ok]
  decide +kernel
def t145456 : CertTree := (.conflictDup 3 5 5 7)
theorem t145456_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,11,10,0,3,2] [] [] t145456 = true := by
  decide +kernel
def t145455 : CertTree := (.conflictDup 0 3 3 6)
theorem t145455_ok : checkTreeNode 12 85 12 [1,7,11,6,9,4,0,10,0,3,2] [] [] t145455 = true := by
  decide +kernel
def t145454 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145454_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,0,10,0,3,2] [11] [] t145454 = true := by
  decide +kernel
def t145453 : CertTree := (.conflictDup 5 7 8 10)
theorem t145453_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,10,0,11,3,2] [] [] t145453 = true := by
  decide +kernel
def t145452 : CertTree := (.branch false t178171 [(2,t178172),(8,t178173)])
theorem t145452_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,10,11,0,3,2] [] [] t145452 = true := by
  dsimp only [t145452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178171_ok,t178172_ok,t178173_ok]
  decide +kernel
def t145451 : CertTree := (.conflictDup 0 3 3 6)
theorem t145451_ok : checkTreeNode 12 85 12 [1,7,11,6,9,4,10,0,0,3,2] [] [] t145451 = true := by
  decide +kernel
def t145450 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145450_ok : checkTreeNode 12 85 12 [1,7,0,6,9,4,10,0,0,3,2] [11] [] t145450 = true := by
  decide +kernel
def t145449 : CertTree := (.conflictDup 1 3 8 11)
theorem t145449_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,0,10,11,3,2] [] [] t145449 = true := by
  decide +kernel
def t145448 : CertTree := (.conflictDup 2 4 5 7)
theorem t145448_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,11,10,0,3,2] [] [] t145448 = true := by
  decide +kernel
def t145447 : CertTree := (.conflictDup 2 4 4 6)
theorem t145447_ok : checkTreeNode 12 85 12 [1,7,9,6,11,4,0,10,0,3,2] [] [] t145447 = true := by
  decide +kernel
def t145446 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145446_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,0,10,0,3,2] [11] [] t145446 = true := by
  decide +kernel
def t145445 : CertTree := (.conflictDup 1 3 8 11)
theorem t145445_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,10,0,11,3,2] [] [] t145445 = true := by
  decide +kernel
def t145444 : CertTree := (.branch false t178168 [(4,t178169),(8,t178170)])
theorem t145444_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,10,11,0,3,2] [] [] t145444 = true := by
  dsimp only [t145444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178168_ok,t178169_ok,t178170_ok]
  decide +kernel
def t145443 : CertTree := (.conflictDup 2 4 4 6)
theorem t145443_ok : checkTreeNode 12 85 12 [1,7,9,6,11,4,10,0,0,3,2] [] [] t145443 = true := by
  decide +kernel
def t145442 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145442_ok : checkTreeNode 12 85 12 [1,7,9,6,0,4,10,0,0,3,2] [11] [] t145442 = true := by
  decide +kernel
def t106085 : CertTree := (.advance 5 7 t145519)
theorem t106085_ok : checkTreeNode 12 85 11 [1,9,0,6,0,4,7,8,0,3,2] [] [] t106085 = true := by
  dsimp only [t106085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145519_ok]
  decide +kernel
def t106084 : CertTree := (.advance 5 7 t145518)
theorem t106084_ok : checkTreeNode 12 85 11 [1,9,0,6,8,4,7,0,0,3,2] [] [] t106084 = true := by
  dsimp only [t106084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145518_ok]
  decide +kernel
def t106083 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106083_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,7,9,10,3,2] [] [] t106083 = true := by
  decide +kernel
def t106082 : CertTree := (.conflictDup 3 5 6 8)
theorem t106082_ok : checkTreeNode 12 85 11 [1,0,8,6,10,4,7,9,0,3,2] [] [] t106082 = true := by
  decide +kernel
def t106081 : CertTree := (.conflictDup 0 2 5 7)
theorem t106081_ok : checkTreeNode 12 85 11 [1,10,8,6,0,4,7,9,0,3,2] [] [] t106081 = true := by
  decide +kernel
def t106080 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106080_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,7,9,0,3,2] [10] [] t106080 = true := by
  decide +kernel
def t106079 : CertTree := (.advance 5 7 t145517)
theorem t106079_ok : checkTreeNode 12 85 11 [1,9,8,6,0,4,7,0,0,3,2] [] [] t106079 = true := by
  dsimp only [t106079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145517_ok]
  decide +kernel
def t106078 : CertTree := (.advance 5 7 t145516)
theorem t106078_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,7,0,10,3,2] [] [] t106078 = true := by
  dsimp only [t106078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145516_ok]
  decide +kernel
def t106077 : CertTree := (.advance 5 7 t145515)
theorem t106077_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,7,10,0,3,2] [] [] t106077 = true := by
  dsimp only [t106077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145515_ok]
  decide +kernel
def t106076 : CertTree := (.advance 5 7 t145514)
theorem t106076_ok : checkTreeNode 12 85 11 [1,8,0,6,10,4,7,0,0,3,2] [] [] t106076 = true := by
  dsimp only [t106076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145514_ok]
  decide +kernel
def t106075 : CertTree := (.advance 5 7 t145513)
theorem t106075_ok : checkTreeNode 12 85 11 [1,8,10,6,0,4,7,0,0,3,2] [] [] t106075 = true := by
  dsimp only [t106075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145513_ok]
  decide +kernel
def t106074 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t106074_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,7,0,0,3,2] [10] [] t106074 = true := by
  decide +kernel
def t106073 : CertTree := (.advance 4 6 t145512)
theorem t106073_ok : checkTreeNode 12 85 11 [1,9,0,6,7,4,0,8,0,3,2] [] [] t106073 = true := by
  dsimp only [t106073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145512_ok]
  decide +kernel
def t106072 : CertTree := (.conflictDup 3 5 8 10)
theorem t106072_ok : checkTreeNode 12 85 11 [1,8,0,6,7,4,0,0,10,3,2] [] [] t106072 = true := by
  decide +kernel
def t106071 : CertTree := (.advance 4 6 t145511)
theorem t106071_ok : checkTreeNode 12 85 11 [1,8,0,6,7,4,0,10,0,3,2] [] [] t106071 = true := by
  dsimp only [t106071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145511_ok]
  decide +kernel
def t106070 : CertTree := (.advance 4 6 t145510)
theorem t106070_ok : checkTreeNode 12 85 11 [1,8,0,6,7,4,10,0,0,3,2] [] [] t106070 = true := by
  dsimp only [t106070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145510_ok]
  decide +kernel
def t106069 : CertTree := (.dual 6 [(1,p 0xbae890730739439c8)] [])
theorem t106069_ok : checkTreeNode 12 85 11 [1,8,10,6,7,4,0,0,0,3,2] [] [] t106069 = true := by
  decide +kernel
def t106068 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t106068_ok : checkTreeNode 12 85 11 [1,8,0,6,7,4,0,0,0,3,2] [10] [] t106068 = true := by
  decide +kernel
def t106067 : CertTree := (.branch false t145506 [(4,t145507),(6,t145508),(8,t145509)])
theorem t106067_ok : checkTreeNode 12 85 11 [1,9,7,6,0,4,0,8,0,3,2] [] [] t106067 = true := by
  dsimp only [t106067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145506_ok,t145507_ok,t145508_ok,t145509_ok]
  decide +kernel
def t106066 : CertTree := (.conflictDup 2 4 8 10)
theorem t106066_ok : checkTreeNode 12 85 11 [1,0,7,6,0,4,8,9,10,3,2] [] [] t106066 = true := by
  decide +kernel
def t106065 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t106065_ok : checkTreeNode 12 85 11 [1,0,7,6,10,4,8,9,0,3,2] [] [] t106065 = true := by
  decide +kernel
def t106064 : CertTree := (.conflictDup 1 3 6 8)
theorem t106064_ok : checkTreeNode 12 85 11 [1,10,7,6,0,4,8,9,0,3,2] [] [] t106064 = true := by
  decide +kernel
def t106063 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106063_ok : checkTreeNode 12 85 11 [1,0,7,6,0,4,8,9,0,3,2] [10] [] t106063 = true := by
  decide +kernel
def t106062 : CertTree := (.branch false t145502 [(4,t145503),(7,t145504),(8,t145505)])
theorem t106062_ok : checkTreeNode 12 85 11 [1,9,7,6,0,4,8,0,0,3,2] [] [] t106062 = true := by
  dsimp only [t106062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145502_ok,t145503_ok,t145504_ok,t145505_ok]
  decide +kernel
def t106061 : CertTree := (.conflictDup 1 3 8 11)
theorem t106061_ok : checkTreeNode 12 85 11 [1,8,7,6,0,4,0,0,10,3,2] [] [] t106061 = true := by
  decide +kernel
def t106060 : CertTree := (.branch false t145498 [(4,t145499),(6,t145500),(8,t145501)])
theorem t106060_ok : checkTreeNode 12 85 11 [1,8,7,6,0,4,0,10,0,3,2] [] [] t106060 = true := by
  dsimp only [t106060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145498_ok,t145499_ok,t145500_ok,t145501_ok]
  decide +kernel
def t106059 : CertTree := (.branch false t145494 [(4,t145495),(7,t145496),(8,t145497)])
theorem t106059_ok : checkTreeNode 12 85 11 [1,8,7,6,0,4,10,0,0,3,2] [] [] t106059 = true := by
  dsimp only [t106059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145494_ok,t145495_ok,t145496_ok,t145497_ok]
  decide +kernel
def t106058 : CertTree := (.conflictDup 0 3 3 5)
theorem t106058_ok : checkTreeNode 12 85 11 [1,8,7,6,10,4,0,0,0,3,2] [] [] t106058 = true := by
  decide +kernel
def t106057 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t106057_ok : checkTreeNode 12 85 11 [1,8,7,6,0,4,0,0,0,3,2] [10] [] t106057 = true := by
  decide +kernel
def t106056 : CertTree := (.branch false t145490 [(2,t145491),(4,t145492),(6,t145493)])
theorem t106056_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,0,10,9,3,2] [] [] t106056 = true := by
  dsimp only [t106056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145490_ok,t145491_ok,t145492_ok,t145493_ok]
  decide +kernel
def t106055 : CertTree := (.conflictDup 5 7 8 11)
theorem t106055_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,10,0,9,3,2] [] [] t106055 = true := by
  decide +kernel
def t106054 : CertTree := (.conflictDup 4 6 8 11)
theorem t106054_ok : checkTreeNode 12 85 11 [1,7,0,6,10,4,0,0,9,3,2] [] [] t106054 = true := by
  decide +kernel
def t106053 : CertTree := (.branch false t145486 [(4,t145487),(6,t145488),(7,t145489)])
theorem t106053_ok : checkTreeNode 12 85 11 [1,7,10,6,0,4,0,0,9,3,2] [] [] t106053 = true := by
  dsimp only [t106053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145486_ok,t145487_ok,t145488_ok,t145489_ok]
  decide +kernel
def t106052 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t106052_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,0,0,9,3,2] [10] [] t106052 = true := by
  decide +kernel
def t106051 : CertTree := (.branch false t145482 [(2,t145483),(4,t145484),(6,t145485)])
theorem t106051_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,0,9,10,3,2] [] [] t106051 = true := by
  dsimp only [t106051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145482_ok,t145483_ok,t145484_ok,t145485_ok]
  decide +kernel
def t106050 : CertTree := (.branch false t145478 [(2,t145479),(4,t145480),(8,t145481)])
theorem t106050_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,10,9,0,3,2] [] [] t106050 = true := by
  dsimp only [t106050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145478_ok,t145479_ok,t145480_ok,t145481_ok]
  decide +kernel
def t106049 : CertTree := (.branch false t145474 [(2,t145475),(6,t145476),(8,t145477)])
theorem t106049_ok : checkTreeNode 12 85 11 [1,7,0,6,10,4,0,9,0,3,2] [] [] t106049 = true := by
  dsimp only [t106049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145474_ok,t145475_ok,t145476_ok,t145477_ok]
  decide +kernel
def t106048 : CertTree := (.branch false t145470 [(4,t145471),(6,t145472),(8,t145473)])
theorem t106048_ok : checkTreeNode 12 85 11 [1,7,10,6,0,4,0,9,0,3,2] [] [] t106048 = true := by
  dsimp only [t106048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145470_ok,t145471_ok,t145472_ok,t145473_ok]
  decide +kernel
def t106047 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106047_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,0,9,0,3,2] [10] [] t106047 = true := by
  decide +kernel
def t106046 : CertTree := (.conflictDup 5 7 8 10)
theorem t106046_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,9,0,10,3,2] [] [] t106046 = true := by
  decide +kernel
def t106045 : CertTree := (.branch false t145466 [(2,t145467),(4,t145468),(8,t145469)])
theorem t106045_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,9,10,0,3,2] [] [] t106045 = true := by
  dsimp only [t106045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145466_ok,t145467_ok,t145468_ok,t145469_ok]
  decide +kernel
def t106044 : CertTree := (.branch false t145462 [(2,t145463),(7,t145464),(8,t145465)])
theorem t106044_ok : checkTreeNode 12 85 11 [1,7,0,6,10,4,9,0,0,3,2] [] [] t106044 = true := by
  dsimp only [t106044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145462_ok,t145463_ok,t145464_ok,t145465_ok]
  decide +kernel
def t106043 : CertTree := (.branch false t145458 [(4,t145459),(7,t145460),(8,t145461)])
theorem t106043_ok : checkTreeNode 12 85 11 [1,7,10,6,0,4,9,0,0,3,2] [] [] t106043 = true := by
  dsimp only [t106043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145458_ok,t145459_ok,t145460_ok,t145461_ok]
  decide +kernel
def t106042 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t106042_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,9,0,0,3,2] [10] [] t106042 = true := by
  decide +kernel
def t106041 : CertTree := (.conflictDup 3 5 8 11)
theorem t106041_ok : checkTreeNode 12 85 11 [1,7,0,6,9,4,0,0,10,3,2] [] [] t106041 = true := by
  decide +kernel
def t106040 : CertTree := (.branch false t145454 [(2,t145455),(6,t145456),(8,t145457)])
theorem t106040_ok : checkTreeNode 12 85 11 [1,7,0,6,9,4,0,10,0,3,2] [] [] t106040 = true := by
  dsimp only [t106040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145454_ok,t145455_ok,t145456_ok,t145457_ok]
  decide +kernel
def t106039 : CertTree := (.branch false t145450 [(2,t145451),(7,t145452),(8,t145453)])
theorem t106039_ok : checkTreeNode 12 85 11 [1,7,0,6,9,4,10,0,0,3,2] [] [] t106039 = true := by
  dsimp only [t106039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145450_ok,t145451_ok,t145452_ok,t145453_ok]
  decide +kernel
def t106038 : CertTree := (.dual 6 [(1,p 0xbae890730739439c8)] [])
theorem t106038_ok : checkTreeNode 12 85 11 [1,7,10,6,9,4,0,0,0,3,2] [] [] t106038 = true := by
  decide +kernel
def t106037 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t106037_ok : checkTreeNode 12 85 11 [1,7,0,6,9,4,0,0,0,3,2] [10] [] t106037 = true := by
  decide +kernel
def t106036 : CertTree := (.conflictDup 2 4 8 11)
theorem t106036_ok : checkTreeNode 12 85 11 [1,7,9,6,0,4,0,0,10,3,2] [] [] t106036 = true := by
  decide +kernel
def t106035 : CertTree := (.branch false t145446 [(4,t145447),(6,t145448),(8,t145449)])
theorem t106035_ok : checkTreeNode 12 85 11 [1,7,9,6,0,4,0,10,0,3,2] [] [] t106035 = true := by
  dsimp only [t106035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145446_ok,t145447_ok,t145448_ok,t145449_ok]
  decide +kernel
def t106034 : CertTree := (.branch false t145442 [(4,t145443),(7,t145444),(8,t145445)])
theorem t106034_ok : checkTreeNode 12 85 11 [1,7,9,6,0,4,10,0,0,3,2] [] [] t106034 = true := by
  dsimp only [t106034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145442_ok,t145443_ok,t145444_ok,t145445_ok]
  decide +kernel
def t106033 : CertTree := (.conflictDup 1 3 3 5)
theorem t106033_ok : checkTreeNode 12 85 11 [1,7,9,6,10,4,0,0,0,3,2] [] [] t106033 = true := by
  decide +kernel
def t106032 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t106032_ok : checkTreeNode 12 85 11 [1,7,9,6,0,4,0,0,0,3,2] [10] [] t106032 = true := by
  decide +kernel
def t68124 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t68124_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,7,8,9,3,2] [] [] t68124 = true := by
  decide +kernel
def t68123 : CertTree := (.conflictDup 3 5 6 8)
theorem t68123_ok : checkTreeNode 12 85 10 [1,0,0,6,9,4,7,8,0,3,2] [] [] t68123 = true := by
  decide +kernel
def t68122 : CertTree := (.conflictDup 2 4 6 8)
theorem t68122_ok : checkTreeNode 12 85 10 [1,0,9,6,0,4,7,8,0,3,2] [] [] t68122 = true := by
  decide +kernel
def t68121 : CertTree := (.advance 0 2 t106085)
theorem t68121_ok : checkTreeNode 12 85 10 [1,9,0,6,0,4,7,8,0,3,2] [] [] t68121 = true := by
  dsimp only [t68121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106085_ok]
  decide +kernel
def t68120 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68120_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,7,8,0,3,2] [9] [] t68120 = true := by
  decide +kernel
def t68119 : CertTree := (.conflictDup 3 5 8 11)
theorem t68119_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,7,0,9,3,2] [] [] t68119 = true := by
  decide +kernel
def t68118 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68118_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,7,9,0,3,2] [] [] t68118 = true := by
  decide +kernel
def t68117 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t68117_ok : checkTreeNode 12 85 10 [1,0,9,6,8,4,7,0,0,3,2] [] [] t68117 = true := by
  decide +kernel
def t68116 : CertTree := (.advance 0 2 t106084)
theorem t68116_ok : checkTreeNode 12 85 10 [1,9,0,6,8,4,7,0,0,3,2] [] [] t68116 = true := by
  dsimp only [t68116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106084_ok]
  decide +kernel
def t68115 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68115_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,7,0,0,3,2] [9] [] t68115 = true := by
  decide +kernel
def t68114 : CertTree := (.conflictDup 2 4 8 11)
theorem t68114_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,7,0,9,3,2] [] [] t68114 = true := by
  decide +kernel
def t68113 : CertTree := (.branch false t106080 [(1,t106081),(4,t106082),(8,t106083)])
theorem t68113_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,7,9,0,3,2] [] [] t68113 = true := by
  dsimp only [t68113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106080_ok,t106081_ok,t106082_ok,t106083_ok]
  decide +kernel
def t68112 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t68112_ok : checkTreeNode 12 85 10 [1,0,8,6,9,4,7,0,0,3,2] [] [] t68112 = true := by
  decide +kernel
def t68111 : CertTree := (.advance 0 2 t106079)
theorem t68111_ok : checkTreeNode 12 85 10 [1,9,8,6,0,4,7,0,0,3,2] [] [] t68111 = true := by
  dsimp only [t68111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106079_ok]
  decide +kernel
def t68110 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68110_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,7,0,0,3,2] [9] [] t68110 = true := by
  decide +kernel
def t68109 : CertTree := (.branch false t106074 [(2,t106075),(4,t106076),(7,t106077),(8,t106078)])
theorem t68109_ok : checkTreeNode 12 85 10 [1,8,0,6,0,4,7,0,0,3,2] [] [] t68109 = true := by
  dsimp only [t68109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106074_ok,t106075_ok,t106076_ok,t106077_ok,t106078_ok]
  decide +kernel
def t68108 : CertTree := (.conflictDup 3 6 7 9)
theorem t68108_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,0,8,9,3,2] [] [] t68108 = true := by
  decide +kernel
def t68107 : CertTree := (.conflictDup 3 6 6 8)
theorem t68107_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,9,8,0,3,2] [] [] t68107 = true := by
  decide +kernel
def t68106 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t68106_ok : checkTreeNode 12 85 10 [1,0,9,6,7,4,0,8,0,3,2] [] [] t68106 = true := by
  decide +kernel
def t68105 : CertTree := (.advance 0 2 t106073)
theorem t68105_ok : checkTreeNode 12 85 10 [1,9,0,6,7,4,0,8,0,3,2] [] [] t68105 = true := by
  dsimp only [t68105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106073_ok]
  decide +kernel
def t68104 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68104_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,0,8,0,3,2] [9] [] t68104 = true := by
  decide +kernel
def t68103 : CertTree := (.conflictDup 5 7 8 10)
theorem t68103_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,8,0,9,3,2] [] [] t68103 = true := by
  decide +kernel
def t68102 : CertTree := (.conflictDup 3 6 6 8)
theorem t68102_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,8,9,0,3,2] [] [] t68102 = true := by
  decide +kernel
def t68101 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t68101_ok : checkTreeNode 12 85 10 [1,0,9,6,7,4,8,0,0,3,2] [] [] t68101 = true := by
  decide +kernel
def t68100 : CertTree := (.dual 10000 [(3333,p 0x5c842018c6),(6667,p 0x842018c6)] [])
theorem t68100_ok : checkTreeNode 12 85 10 [1,9,0,6,7,4,8,0,0,3,2] [] [] t68100 = true := by
  decide +kernel
def t68099 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68099_ok : checkTreeNode 12 85 10 [1,0,0,6,7,4,8,0,0,3,2] [9] [] t68099 = true := by
  decide +kernel
def t68098 : CertTree := (.branch false t106068 [(2,t106069),(6,t106070),(7,t106071),(8,t106072)])
theorem t68098_ok : checkTreeNode 12 85 10 [1,8,0,6,7,4,0,0,0,3,2] [] [] t68098 = true := by
  dsimp only [t68098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106068_ok,t106069_ok,t106070_ok,t106071_ok,t106072_ok]
  decide +kernel
def t68097 : CertTree := (.dual 10002 [(714,p 0x1724e61e314818a3122082),(238,p 0x1120e61a314818a3122082),(477,p 0x1120e61a314814a3122082),(238,p 0x111ce61a314814a3122082)] [])
theorem t68097_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,0,8,9,3,2] [] [] t68097 = true := by
  decide +kernel
def t68096 : CertTree := (.conflictDup 2 4 5 7)
theorem t68096_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,9,8,0,3,2] [] [] t68096 = true := by
  decide +kernel
def t68095 : CertTree := (.conflictDup 2 4 4 6)
theorem t68095_ok : checkTreeNode 12 85 10 [1,0,7,6,9,4,0,8,0,3,2] [] [] t68095 = true := by
  decide +kernel
def t68094 : CertTree := (.advance 0 2 t106067)
theorem t68094_ok : checkTreeNode 12 85 10 [1,9,7,6,0,4,0,8,0,3,2] [] [] t68094 = true := by
  dsimp only [t68094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106067_ok]
  decide +kernel
def t68093 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68093_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,0,8,0,3,2] [9] [] t68093 = true := by
  decide +kernel
def t68092 : CertTree := (.conflictDup 5 7 8 10)
theorem t68092_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,8,0,9,3,2] [] [] t68092 = true := by
  decide +kernel
def t68091 : CertTree := (.branch false t106063 [(1,t106064),(4,t106065),(8,t106066)])
theorem t68091_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,8,9,0,3,2] [] [] t68091 = true := by
  dsimp only [t68091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106063_ok,t106064_ok,t106065_ok,t106066_ok]
  decide +kernel
def t68090 : CertTree := (.conflictDup 2 4 4 6)
theorem t68090_ok : checkTreeNode 12 85 10 [1,0,7,6,9,4,8,0,0,3,2] [] [] t68090 = true := by
  decide +kernel
def t68089 : CertTree := (.advance 0 2 t106062)
theorem t68089_ok : checkTreeNode 12 85 10 [1,9,7,6,0,4,8,0,0,3,2] [] [] t68089 = true := by
  dsimp only [t68089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106062_ok]
  decide +kernel
def t68088 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68088_ok : checkTreeNode 12 85 10 [1,0,7,6,0,4,8,0,0,3,2] [9] [] t68088 = true := by
  decide +kernel
def t68087 : CertTree := (.branch false t106057 [(4,t106058),(6,t106059),(7,t106060),(8,t106061)])
theorem t68087_ok : checkTreeNode 12 85 10 [1,8,7,6,0,4,0,0,0,3,2] [] [] t68087 = true := by
  dsimp only [t68087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106057_ok,t106058_ok,t106059_ok,t106060_ok,t106061_ok]
  decide +kernel
def t68086 : CertTree := (.branch false t106052 [(2,t106053),(4,t106054),(6,t106055),(7,t106056)])
theorem t68086_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,0,0,9,3,2] [] [] t68086 = true := by
  dsimp only [t68086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106052_ok,t106053_ok,t106054_ok,t106055_ok,t106056_ok]
  decide +kernel
def t68085 : CertTree := (.branch false t106047 [(2,t106048),(4,t106049),(6,t106050),(8,t106051)])
theorem t68085_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,0,9,0,3,2] [] [] t68085 = true := by
  dsimp only [t68085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106047_ok,t106048_ok,t106049_ok,t106050_ok,t106051_ok]
  decide +kernel
def t68084 : CertTree := (.branch false t106042 [(2,t106043),(4,t106044),(7,t106045),(8,t106046)])
theorem t68084_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,9,0,0,3,2] [] [] t68084 = true := by
  dsimp only [t68084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106042_ok,t106043_ok,t106044_ok,t106045_ok,t106046_ok]
  decide +kernel
def t68083 : CertTree := (.branch false t106037 [(2,t106038),(6,t106039),(7,t106040),(8,t106041)])
theorem t68083_ok : checkTreeNode 12 85 10 [1,7,0,6,9,4,0,0,0,3,2] [] [] t68083 = true := by
  dsimp only [t68083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106037_ok,t106038_ok,t106039_ok,t106040_ok,t106041_ok]
  decide +kernel
def t68082 : CertTree := (.branch false t106032 [(4,t106033),(6,t106034),(7,t106035),(8,t106036)])
theorem t68082_ok : checkTreeNode 12 85 10 [1,7,9,6,0,4,0,0,0,3,2] [] [] t68082 = true := by
  dsimp only [t68082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106032_ok,t106033_ok,t106034_ok,t106035_ok,t106036_ok]
  decide +kernel
def t68081 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t68081_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,0,0,0,3,2] [9] [] t68081 = true := by
  decide +kernel
def t36588 : CertTree := (.conflictDup 5 7 8 10)
theorem t36588_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,7,0,8,3,2] [] [] t36588 = true := by
  decide +kernel
def t36587 : CertTree := (.branch false t68120 [(1,t68121),(2,t68122),(4,t68123),(8,t68124)])
theorem t36587_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,7,8,0,3,2] [] [] t36587 = true := by
  dsimp only [t36587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68120_ok,t68121_ok,t68122_ok,t68123_ok,t68124_ok]
  decide +kernel
def t36586 : CertTree := (.branch false t68115 [(1,t68116),(2,t68117),(7,t68118),(8,t68119)])
theorem t36586_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,7,0,0,3,2] [] [] t36586 = true := by
  dsimp only [t36586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68115_ok,t68116_ok,t68117_ok,t68118_ok,t68119_ok]
  decide +kernel
def t36585 : CertTree := (.branch false t68110 [(1,t68111),(4,t68112),(7,t68113),(8,t68114)])
theorem t36585_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,7,0,0,3,2] [] [] t36585 = true := by
  dsimp only [t36585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68110_ok,t68111_ok,t68112_ok,t68113_ok,t68114_ok]
  decide +kernel
def t36584 : CertTree := (.advance 0 2 t68109)
theorem t36584_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,7,0,0,3,2] [] [] t36584 = true := by
  dsimp only [t36584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68109_ok]
  decide +kernel
def t36583 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t36583_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,7,0,0,3,2] [8] [] t36583 = true := by
  decide +kernel
def t36582 : CertTree := (.conflictDup 3 5 8 11)
theorem t36582_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,0,0,8,3,2] [] [] t36582 = true := by
  decide +kernel
def t36581 : CertTree := (.branch false t68104 [(1,t68105),(2,t68106),(6,t68107),(8,t68108)])
theorem t36581_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,0,8,0,3,2] [] [] t36581 = true := by
  dsimp only [t36581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68104_ok,t68105_ok,t68106_ok,t68107_ok,t68108_ok]
  decide +kernel
def t36580 : CertTree := (.branch false t68099 [(1,t68100),(2,t68101),(7,t68102),(8,t68103)])
theorem t36580_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,8,0,0,3,2] [] [] t36580 = true := by
  dsimp only [t36580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68099_ok,t68100_ok,t68101_ok,t68102_ok,t68103_ok]
  decide +kernel
def t36579 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36579_ok : checkTreeNode 12 85 9 [1,0,8,6,7,4,0,0,0,3,2] [] [] t36579 = true := by
  decide +kernel
def t36578 : CertTree := (.advance 0 2 t68098)
theorem t36578_ok : checkTreeNode 12 85 9 [1,8,0,6,7,4,0,0,0,3,2] [] [] t36578 = true := by
  dsimp only [t36578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68098_ok]
  decide +kernel
def t36577 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t36577_ok : checkTreeNode 12 85 9 [1,0,0,6,7,4,0,0,0,3,2] [8] [] t36577 = true := by
  decide +kernel
def t36576 : CertTree := (.conflictDup 2 4 8 11)
theorem t36576_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,0,0,8,3,2] [] [] t36576 = true := by
  decide +kernel
def t36575 : CertTree := (.branch false t68093 [(1,t68094),(4,t68095),(6,t68096),(8,t68097)])
theorem t36575_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,0,8,0,3,2] [] [] t36575 = true := by
  dsimp only [t36575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68093_ok,t68094_ok,t68095_ok,t68096_ok,t68097_ok]
  decide +kernel
def t36574 : CertTree := (.branch false t68088 [(1,t68089),(4,t68090),(7,t68091),(8,t68092)])
theorem t36574_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,8,0,0,3,2] [] [] t36574 = true := by
  dsimp only [t36574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68088_ok,t68089_ok,t68090_ok,t68091_ok,t68092_ok]
  decide +kernel
def t36573 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36573_ok : checkTreeNode 12 85 9 [1,0,7,6,8,4,0,0,0,3,2] [] [] t36573 = true := by
  decide +kernel
def t36572 : CertTree := (.advance 0 2 t68087)
theorem t36572_ok : checkTreeNode 12 85 9 [1,8,7,6,0,4,0,0,0,3,2] [] [] t36572 = true := by
  dsimp only [t36572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68087_ok]
  decide +kernel
def t36571 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36571_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,0,0,0,3,2] [8] [] t36571 = true := by
  decide +kernel
def t36570 : CertTree := (.branch false t68081 [(2,t68082),(4,t68083),(6,t68084),(7,t68085),(8,t68086)])
theorem t36570_ok : checkTreeNode 12 85 9 [1,7,0,6,0,4,0,0,0,3,2] [] [] t36570 = true := by
  dsimp only [t36570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68081_ok,t68082_ok,t68083_ok,t68084_ok,t68085_ok,t68086_ok]
  decide +kernel
def t18506 : CertTree := (.branch false t36583 [(1,t36584),(2,t36585),(4,t36586),(7,t36587),(8,t36588)])
theorem t18506_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,7,0,0,3,2] [] [] t18506 = true := by
  dsimp only [t18506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36583_ok,t36584_ok,t36585_ok,t36586_ok,t36587_ok,t36588_ok]
  decide +kernel
def t18505 : CertTree := (.branch false t36577 [(1,t36578),(2,t36579),(6,t36580),(7,t36581),(8,t36582)])
theorem t18505_ok : checkTreeNode 12 85 8 [1,0,0,6,7,4,0,0,0,3,2] [] [] t18505 = true := by
  dsimp only [t18505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36577_ok,t36578_ok,t36579_ok,t36580_ok,t36581_ok,t36582_ok]
  decide +kernel
def t18504 : CertTree := (.branch false t36571 [(1,t36572),(4,t36573),(6,t36574),(7,t36575),(8,t36576)])
theorem t18504_ok : checkTreeNode 12 85 8 [1,0,7,6,0,4,0,0,0,3,2] [] [] t18504 = true := by
  dsimp only [t18504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36571_ok,t36572_ok,t36573_ok,t36574_ok,t36575_ok,t36576_ok]
  decide +kernel
def t18503 : CertTree := (.advance 0 2 t36570)
theorem t18503_ok : checkTreeNode 12 85 8 [1,7,0,6,0,4,0,0,0,3,2] [] [] t18503 = true := by
  dsimp only [t18503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36570_ok]
  decide +kernel
end Pure12L85
