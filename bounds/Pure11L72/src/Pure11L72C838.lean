import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224215 : CertTree := (.conflictDup 3 6 7 10)
theorem t224215_ok : checkTreeNode 11 72 15 [3,1,12,10,8,7,2,14,6,5] [] [] t224215 = true := by
  decide +kernel
def t224214 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t224214_ok : checkTreeNode 11 72 15 [3,1,12,10,8,7,2,0,6,5] [14] [] t224214 = true := by
  decide +kernel
def t224213 : CertTree := (.conflictDup 3 6 7 10)
theorem t224213_ok : checkTreeNode 11 72 15 [3,1,12,8,10,7,2,14,6,5] [] [] t224213 = true := by
  decide +kernel
def t224212 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224212_ok : checkTreeNode 11 72 15 [3,1,12,8,10,7,2,0,6,5] [14] [] t224212 = true := by
  decide +kernel
def t216241 : CertTree := (.branch false t224214 [(7,t224215)])
theorem t216241_ok : checkTreeNode 11 72 14 [3,1,12,10,8,7,2,0,6,5] [] [] t216241 = true := by
  dsimp only [t216241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224214_ok,t224215_ok]
  decide +kernel
def t216240 : CertTree := (.branch false t224212 [(7,t224213)])
theorem t216240_ok : checkTreeNode 11 72 14 [3,1,12,8,10,7,2,0,6,5] [] [] t216240 = true := by
  dsimp only [t216240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224212_ok,t224213_ok]
  decide +kernel
def t216239 : CertTree := (.conflictDup 1 4 7 10)
theorem t216239_ok : checkTreeNode 11 72 14 [3,1,13,9,7,8,2,12,6,5] [] [] t216239 = true := by
  decide +kernel
def t216238 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216238_ok : checkTreeNode 11 72 14 [3,1,0,9,7,8,2,12,6,5] [13] [] t216238 = true := by
  decide +kernel
def t216237 : CertTree := (.conflictDup 1 4 7 9)
theorem t216237_ok : checkTreeNode 11 72 14 [3,1,8,10,7,0,2,13,6,5] [] [] t216237 = true := by
  decide +kernel
def t216236 : CertTree := (.conflictDup 0 4 4 7)
theorem t216236_ok : checkTreeNode 11 72 14 [3,1,8,10,7,13,2,0,6,5] [] [] t216236 = true := by
  decide +kernel
def t216235 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t216235_ok : checkTreeNode 11 72 14 [3,1,8,10,7,0,2,0,6,5] [13] [] t216235 = true := by
  decide +kernel
def t216234 : CertTree := (.conflictDup 2 4 6 9)
theorem t216234_ok : checkTreeNode 11 72 14 [3,1,13,7,9,8,2,12,6,5] [] [] t216234 = true := by
  decide +kernel
def t216233 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216233_ok : checkTreeNode 11 72 14 [3,1,0,7,9,8,2,12,6,5] [13] [] t216233 = true := by
  decide +kernel
def t216232 : CertTree := (.conflictDup 1 4 7 9)
theorem t216232_ok : checkTreeNode 11 72 14 [3,1,10,9,0,6,2,13,7,5] [] [] t216232 = true := by
  decide +kernel
def t216231 : CertTree := (.conflictDup 2 4 4 6)
theorem t216231_ok : checkTreeNode 11 72 14 [3,1,10,9,13,6,2,0,7,5] [] [] t216231 = true := by
  decide +kernel
def t216230 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216230_ok : checkTreeNode 11 72 14 [3,1,10,9,0,6,2,0,7,5] [13] [] t216230 = true := by
  decide +kernel
def t199854 : CertTree := (.conflictDup 3 5 7 9)
theorem t199854_ok : checkTreeNode 11 72 13 [3,1,0,10,8,7,2,12,6,5] [] [] t199854 = true := by
  decide +kernel
def t199853 : CertTree := (.advance 1 3 t216241)
theorem t199853_ok : checkTreeNode 11 72 13 [3,1,12,10,8,7,2,0,6,5] [] [] t199853 = true := by
  dsimp only [t199853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216241_ok]
  decide +kernel
def t199852 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199852_ok : checkTreeNode 11 72 13 [3,1,0,10,8,7,2,0,6,5] [12] [] t199852 = true := by
  decide +kernel
def t199851 : CertTree := (.conflictDup 3 5 7 9)
theorem t199851_ok : checkTreeNode 11 72 13 [3,1,0,8,10,7,2,12,6,5] [] [] t199851 = true := by
  decide +kernel
def t199850 : CertTree := (.advance 1 3 t216240)
theorem t199850_ok : checkTreeNode 11 72 13 [3,1,12,8,10,7,2,0,6,5] [] [] t199850 = true := by
  dsimp only [t199850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216240_ok]
  decide +kernel
def t199849 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199849_ok : checkTreeNode 11 72 13 [3,1,0,8,10,7,2,0,6,5] [12] [] t199849 = true := by
  decide +kernel
def t199848 : CertTree := (.branch false t216238 [(2,t216239)])
theorem t199848_ok : checkTreeNode 11 72 13 [3,1,0,9,7,8,2,12,6,5] [] [] t199848 = true := by
  dsimp only [t199848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216238_ok,t216239_ok]
  decide +kernel
def t199847 : CertTree := (.conflictDup 0 3 3 5)
theorem t199847_ok : checkTreeNode 11 72 13 [3,1,12,9,7,8,2,0,6,5] [] [] t199847 = true := by
  decide +kernel
def t199846 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199846_ok : checkTreeNode 11 72 13 [3,1,0,9,7,8,2,0,6,5] [12] [] t199846 = true := by
  decide +kernel
def t199845 : CertTree := (.conflictDup 1 4 7 9)
theorem t199845_ok : checkTreeNode 11 72 13 [3,1,9,8,7,0,2,12,6,5] [] [] t199845 = true := by
  decide +kernel
def t199844 : CertTree := (.conflictDup 0 4 4 7)
theorem t199844_ok : checkTreeNode 11 72 13 [3,1,9,8,7,12,2,0,6,5] [] [] t199844 = true := by
  decide +kernel
def t199843 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199843_ok : checkTreeNode 11 72 13 [3,1,9,8,7,0,2,0,6,5] [12] [] t199843 = true := by
  decide +kernel
def t199842 : CertTree := (.branch false t216235 [(5,t216236),(7,t216237)])
theorem t199842_ok : checkTreeNode 11 72 13 [3,1,8,10,7,0,2,0,6,5] [] [] t199842 = true := by
  dsimp only [t199842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216235_ok,t216236_ok,t216237_ok]
  decide +kernel
def t199841 : CertTree := (.branch false t216233 [(2,t216234)])
theorem t199841_ok : checkTreeNode 11 72 13 [3,1,0,7,9,8,2,12,6,5] [] [] t199841 = true := by
  dsimp only [t199841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216233_ok,t216234_ok]
  decide +kernel
def t199840 : CertTree := (.conflictDup 2 4 4 7)
theorem t199840_ok : checkTreeNode 11 72 13 [3,1,12,7,9,8,2,0,6,5] [] [] t199840 = true := by
  decide +kernel
def t199839 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199839_ok : checkTreeNode 11 72 13 [3,1,0,7,9,8,2,0,6,5] [12] [] t199839 = true := by
  decide +kernel
def t199838 : CertTree := (.conflictDup 1 5 6 10)
theorem t199838_ok : checkTreeNode 11 72 13 [3,1,9,7,8,0,2,12,6,5] [] [] t199838 = true := by
  decide +kernel
def t199837 : CertTree := (.conflictDup 0 4 4 6)
theorem t199837_ok : checkTreeNode 11 72 13 [3,1,9,7,8,12,2,0,6,5] [] [] t199837 = true := by
  decide +kernel
def t199836 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199836_ok : checkTreeNode 11 72 13 [3,1,9,7,8,0,2,0,6,5] [12] [] t199836 = true := by
  decide +kernel
def t199835 : CertTree := (.branch false t216230 [(4,t216231),(7,t216232)])
theorem t199835_ok : checkTreeNode 11 72 13 [3,1,10,9,0,6,2,0,7,5] [] [] t199835 = true := by
  dsimp only [t199835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216230_ok,t216231_ok,t216232_ok]
  decide +kernel
def t172689 : CertTree := (.branch false t199852 [(2,t199853),(7,t199854)])
theorem t172689_ok : checkTreeNode 11 72 12 [3,1,0,10,8,7,2,0,6,5] [] [] t172689 = true := by
  dsimp only [t172689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199852_ok,t199853_ok,t199854_ok]
  decide +kernel
def t172688 : CertTree := (.branch false t199849 [(2,t199850),(7,t199851)])
theorem t172688_ok : checkTreeNode 11 72 12 [3,1,0,8,10,7,2,0,6,5] [] [] t172688 = true := by
  dsimp only [t172688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199849_ok,t199850_ok,t199851_ok]
  decide +kernel
def t172687 : CertTree := (.branch false t199846 [(2,t199847),(7,t199848)])
theorem t172687_ok : checkTreeNode 11 72 12 [3,1,0,9,7,8,2,0,6,5] [] [] t172687 = true := by
  dsimp only [t172687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199846_ok,t199847_ok,t199848_ok]
  decide +kernel
def t172686 : CertTree := (.branch false t199843 [(5,t199844),(7,t199845)])
theorem t172686_ok : checkTreeNode 11 72 12 [3,1,9,8,7,0,2,0,6,5] [] [] t172686 = true := by
  dsimp only [t172686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199843_ok,t199844_ok,t199845_ok]
  decide +kernel
def t172685 : CertTree := (.advance 0 3 t199842)
theorem t172685_ok : checkTreeNode 11 72 12 [3,1,8,10,7,0,2,0,6,5] [] [] t172685 = true := by
  dsimp only [t172685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199842_ok]
  decide +kernel
def t172684 : CertTree := (.branch false t199839 [(2,t199840),(7,t199841)])
theorem t172684_ok : checkTreeNode 11 72 12 [3,1,0,7,9,8,2,0,6,5] [] [] t172684 = true := by
  dsimp only [t172684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199839_ok,t199840_ok,t199841_ok]
  decide +kernel
def t172683 : CertTree := (.branch false t199836 [(5,t199837),(7,t199838)])
theorem t172683_ok : checkTreeNode 11 72 12 [3,1,9,7,8,0,2,0,6,5] [] [] t172683 = true := by
  dsimp only [t172683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199836_ok,t199837_ok,t199838_ok]
  decide +kernel
def t172682 : CertTree := (.dual 5 [(1,p 0x44731458841842082102)] [])
theorem t172682_ok : checkTreeNode 11 72 12 [3,1,9,0,7,0,2,6,11,5] [] [] t172682 = true := by
  decide +kernel
def t172681 : CertTree := (.conflictDup 0 3 5 7)
theorem t172681_ok : checkTreeNode 11 72 12 [3,1,9,0,7,11,2,6,0,5] [] [] t172681 = true := by
  decide +kernel
def t172680 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t172680_ok : checkTreeNode 11 72 12 [3,1,9,11,7,0,2,6,0,5] [] [] t172680 = true := by
  decide +kernel
def t172679 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t172679_ok : checkTreeNode 11 72 12 [3,1,9,0,7,0,2,6,0,5] [11] [] t172679 = true := by
  decide +kernel
def t172678 : CertTree := (.conflictDup 3 6 6 10)
theorem t172678_ok : checkTreeNode 11 72 12 [3,1,0,10,9,6,2,11,7,5] [] [] t172678 = true := by
  decide +kernel
def t172677 : CertTree := (.conflictDup 1 3 8 10)
theorem t172677_ok : checkTreeNode 11 72 12 [3,1,11,10,9,6,2,0,7,5] [] [] t172677 = true := by
  decide +kernel
def t172676 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172676_ok : checkTreeNode 11 72 12 [3,1,0,10,9,6,2,0,7,5] [11] [] t172676 = true := by
  decide +kernel
def t172675 : CertTree := (.conflictDup 4 7 7 9)
theorem t172675_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,2,11,7,5] [] [] t172675 = true := by
  decide +kernel
def t172674 : CertTree := (.conflictDup 1 3 8 10)
theorem t172674_ok : checkTreeNode 11 72 12 [3,1,11,9,10,6,2,0,7,5] [] [] t172674 = true := by
  decide +kernel
def t172673 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172673_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,2,0,7,5] [11] [] t172673 = true := by
  decide +kernel
def t172672 : CertTree := (.advance 8 10 t199835)
theorem t172672_ok : checkTreeNode 11 72 12 [3,1,10,9,0,6,2,0,7,5] [] [] t172672 = true := by
  dsimp only [t172672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199835_ok]
  decide +kernel
def t172671 : CertTree := (.conflictDup 3 7 7 10)
theorem t172671_ok : checkTreeNode 11 72 12 [3,1,0,10,7,6,2,11,9,5] [] [] t172671 = true := by
  decide +kernel
def t172670 : CertTree := (.conflictDup 0 3 4 7)
theorem t172670_ok : checkTreeNode 11 72 12 [3,1,11,10,7,6,2,0,9,5] [] [] t172670 = true := by
  decide +kernel
def t172669 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172669_ok : checkTreeNode 11 72 12 [3,1,0,10,7,6,2,0,9,5] [11] [] t172669 = true := by
  decide +kernel
def t172668 : CertTree := (.conflictDup 3 7 7 10)
theorem t172668_ok : checkTreeNode 11 72 12 [3,1,0,7,10,6,2,11,9,5] [] [] t172668 = true := by
  decide +kernel
def t172667 : CertTree := (.conflictDup 2 4 4 7)
theorem t172667_ok : checkTreeNode 11 72 12 [3,1,11,7,10,6,2,0,9,5] [] [] t172667 = true := by
  decide +kernel
def t172666 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172666_ok : checkTreeNode 11 72 12 [3,1,0,7,10,6,2,0,9,5] [11] [] t172666 = true := by
  decide +kernel
def t137759 : CertTree := (.conflictDup 6 8 8 10)
theorem t137759_ok : checkTreeNode 11 72 11 [4,1,6,0,8,0,2,10,9,3] [] [] t137759 = true := by
  decide +kernel
def t137758 : CertTree := (.conflictDup 5 7 8 10)
theorem t137758_ok : checkTreeNode 11 72 11 [4,1,6,0,8,10,2,0,9,3] [] [] t137758 = true := by
  decide +kernel
def t137757 : CertTree := (.dual 2 [(1,p 0x44841c398c)] [])
theorem t137757_ok : checkTreeNode 11 72 11 [4,1,6,10,8,0,2,0,9,3] [] [] t137757 = true := by
  decide +kernel
def t137756 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137756_ok : checkTreeNode 11 72 11 [4,1,6,0,8,0,2,0,9,3] [10] [] t137756 = true := by
  decide +kernel
def t137673 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t137673_ok : checkTreeNode 11 72 11 [3,1,0,0,8,7,2,10,6,5] [] [] t137673 = true := by
  decide +kernel
def t137672 : CertTree := (.advance 8 10 t172689)
theorem t137672_ok : checkTreeNode 11 72 11 [3,1,0,10,8,7,2,0,6,5] [] [] t137672 = true := by
  dsimp only [t137672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172689_ok]
  decide +kernel
def t137671 : CertTree := (.conflictDup 1 3 8 10)
theorem t137671_ok : checkTreeNode 11 72 11 [3,1,10,0,8,7,2,0,6,5] [] [] t137671 = true := by
  decide +kernel
def t137670 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137670_ok : checkTreeNode 11 72 11 [3,1,0,0,8,7,2,0,6,5] [10] [] t137670 = true := by
  decide +kernel
def t137669 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t137669_ok : checkTreeNode 11 72 11 [3,1,0,8,0,7,2,10,6,5] [] [] t137669 = true := by
  decide +kernel
def t137668 : CertTree := (.advance 8 10 t172688)
theorem t137668_ok : checkTreeNode 11 72 11 [3,1,0,8,10,7,2,0,6,5] [] [] t137668 = true := by
  dsimp only [t137668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172688_ok]
  decide +kernel
def t137667 : CertTree := (.conflictDup 1 3 8 10)
theorem t137667_ok : checkTreeNode 11 72 11 [3,1,10,8,0,7,2,0,6,5] [] [] t137667 = true := by
  decide +kernel
def t137666 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137666_ok : checkTreeNode 11 72 11 [3,1,0,8,0,7,2,0,6,5] [10] [] t137666 = true := by
  decide +kernel
def t137665 : CertTree := (.advance 8 10 t172687)
theorem t137665_ok : checkTreeNode 11 72 11 [3,1,0,9,7,8,2,0,6,5] [] [] t137665 = true := by
  dsimp only [t137665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172687_ok]
  decide +kernel
def t137664 : CertTree := (.advance 8 10 t172686)
theorem t137664_ok : checkTreeNode 11 72 11 [3,1,9,8,7,0,2,0,6,5] [] [] t137664 = true := by
  dsimp only [t137664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172686_ok]
  decide +kernel
def t137663 : CertTree := (.conflictDup 0 3 6 8)
theorem t137663_ok : checkTreeNode 11 72 11 [3,1,8,0,7,0,2,10,6,5] [] [] t137663 = true := by
  decide +kernel
def t137662 : CertTree := (.conflictDup 0 3 5 7)
theorem t137662_ok : checkTreeNode 11 72 11 [3,1,8,0,7,10,2,0,6,5] [] [] t137662 = true := by
  decide +kernel
def t137661 : CertTree := (.advance 8 10 t172685)
theorem t137661_ok : checkTreeNode 11 72 11 [3,1,8,10,7,0,2,0,6,5] [] [] t137661 = true := by
  dsimp only [t137661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172685_ok]
  decide +kernel
def t137660 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137660_ok : checkTreeNode 11 72 11 [3,1,8,0,7,0,2,0,6,5] [10] [] t137660 = true := by
  decide +kernel
def t137659 : CertTree := (.advance 8 10 t172684)
theorem t137659_ok : checkTreeNode 11 72 11 [3,1,0,7,9,8,2,0,6,5] [] [] t137659 = true := by
  dsimp only [t137659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172684_ok]
  decide +kernel
def t137658 : CertTree := (.advance 8 10 t172683)
theorem t137658_ok : checkTreeNode 11 72 11 [3,1,9,7,8,0,2,0,6,5] [] [] t137658 = true := by
  dsimp only [t137658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172683_ok]
  decide +kernel
def t137657 : CertTree := (.conflictDup 4 6 6 9)
theorem t137657_ok : checkTreeNode 11 72 11 [3,1,0,0,7,10,2,6,9,5] [] [] t137657 = true := by
  decide +kernel
def t137656 : CertTree := (.conflictDup 3 5 6 9)
theorem t137656_ok : checkTreeNode 11 72 11 [3,1,0,10,7,0,2,6,9,5] [] [] t137656 = true := by
  decide +kernel
def t137655 : CertTree := (.conflictDup 0 3 8 10)
theorem t137655_ok : checkTreeNode 11 72 11 [3,1,10,0,7,0,2,6,9,5] [] [] t137655 = true := by
  decide +kernel
def t137654 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t137654_ok : checkTreeNode 11 72 11 [3,1,0,0,7,0,2,6,9,5] [10] [] t137654 = true := by
  decide +kernel
def t137653 : CertTree := (.conflictDup 3 5 7 9)
theorem t137653_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,2,6,10,5] [] [] t137653 = true := by
  decide +kernel
def t137652 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137652_ok : checkTreeNode 11 72 11 [3,1,0,9,7,10,2,6,0,5] [] [] t137652 = true := by
  decide +kernel
def t137651 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t137651_ok : checkTreeNode 11 72 11 [3,1,10,9,7,0,2,6,0,5] [] [] t137651 = true := by
  decide +kernel
def t137650 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137650_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,2,6,0,5] [10] [] t137650 = true := by
  decide +kernel
def t137649 : CertTree := (.branch false t172679 [(3,t172680),(5,t172681),(8,t172682)])
theorem t137649_ok : checkTreeNode 11 72 11 [3,1,9,0,7,0,2,6,0,5] [] [] t137649 = true := by
  dsimp only [t137649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172679_ok,t172680_ok,t172681_ok,t172682_ok]
  decide +kernel
def t137648 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t137648_ok : checkTreeNode 11 72 11 [3,1,0,7,0,10,2,6,9,5] [] [] t137648 = true := by
  decide +kernel
def t137647 : CertTree := (.conflictDup 3 5 6 9)
theorem t137647_ok : checkTreeNode 11 72 11 [3,1,0,7,10,0,2,6,9,5] [] [] t137647 = true := by
  decide +kernel
def t137646 : CertTree := (.conflictDup 0 3 8 10)
theorem t137646_ok : checkTreeNode 11 72 11 [3,1,10,7,0,0,2,6,9,5] [] [] t137646 = true := by
  decide +kernel
def t137645 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137645_ok : checkTreeNode 11 72 11 [3,1,0,7,0,0,2,6,9,5] [10] [] t137645 = true := by
  decide +kernel
def t137644 : CertTree := (.conflictDup 3 5 7 9)
theorem t137644_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,2,6,10,5] [] [] t137644 = true := by
  decide +kernel
def t137643 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137643_ok : checkTreeNode 11 72 11 [3,1,0,7,9,10,2,6,0,5] [] [] t137643 = true := by
  decide +kernel
def t137642 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t137642_ok : checkTreeNode 11 72 11 [3,1,10,7,9,0,2,6,0,5] [] [] t137642 = true := by
  decide +kernel
def t137641 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137641_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,2,6,0,5] [10] [] t137641 = true := by
  decide +kernel
def t137640 : CertTree := (.conflictDup 6 8 8 10)
theorem t137640_ok : checkTreeNode 11 72 11 [3,1,0,0,9,6,2,10,7,5] [] [] t137640 = true := by
  decide +kernel
def t137639 : CertTree := (.branch false t172676 [(2,t172677),(7,t172678)])
theorem t137639_ok : checkTreeNode 11 72 11 [3,1,0,10,9,6,2,0,7,5] [] [] t137639 = true := by
  dsimp only [t137639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172676_ok,t172677_ok,t172678_ok]
  decide +kernel
def t137638 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t137638_ok : checkTreeNode 11 72 11 [3,1,10,0,9,6,2,0,7,5] [] [] t137638 = true := by
  decide +kernel
def t137637 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137637_ok : checkTreeNode 11 72 11 [3,1,0,0,9,6,2,0,7,5] [10] [] t137637 = true := by
  decide +kernel
def t137636 : CertTree := (.conflictDup 6 8 8 10)
theorem t137636_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,2,10,7,5] [] [] t137636 = true := by
  decide +kernel
def t137635 : CertTree := (.branch false t172673 [(2,t172674),(7,t172675)])
theorem t137635_ok : checkTreeNode 11 72 11 [3,1,0,9,10,6,2,0,7,5] [] [] t137635 = true := by
  dsimp only [t137635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172673_ok,t172674_ok,t172675_ok]
  decide +kernel
def t137634 : CertTree := (.advance 1 3 t172672)
theorem t137634_ok : checkTreeNode 11 72 11 [3,1,10,9,0,6,2,0,7,5] [] [] t137634 = true := by
  dsimp only [t137634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172672_ok]
  decide +kernel
def t137633 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137633_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,2,0,7,5] [10] [] t137633 = true := by
  decide +kernel
def t137632 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t137632_ok : checkTreeNode 11 72 11 [3,1,0,0,7,6,2,10,9,5] [] [] t137632 = true := by
  decide +kernel
def t137631 : CertTree := (.branch false t172669 [(2,t172670),(7,t172671)])
theorem t137631_ok : checkTreeNode 11 72 11 [3,1,0,10,7,6,2,0,9,5] [] [] t137631 = true := by
  dsimp only [t137631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172669_ok,t172670_ok,t172671_ok]
  decide +kernel
def t137630 : CertTree := (.conflictDup 0 3 8 10)
theorem t137630_ok : checkTreeNode 11 72 11 [3,1,10,0,7,6,2,0,9,5] [] [] t137630 = true := by
  decide +kernel
def t137629 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137629_ok : checkTreeNode 11 72 11 [3,1,0,0,7,6,2,0,9,5] [10] [] t137629 = true := by
  decide +kernel
def t137628 : CertTree := (.conflictDup 4 7 8 10)
theorem t137628_ok : checkTreeNode 11 72 11 [3,1,0,9,7,6,2,0,10,5] [] [] t137628 = true := by
  decide +kernel
def t137627 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137627_ok : checkTreeNode 11 72 11 [3,1,0,9,7,6,2,10,0,5] [] [] t137627 = true := by
  decide +kernel
def t137626 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t137626_ok : checkTreeNode 11 72 11 [3,1,10,9,7,6,2,0,0,5] [] [] t137626 = true := by
  decide +kernel
def t137625 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137625_ok : checkTreeNode 11 72 11 [3,1,0,9,7,6,2,0,0,5] [10] [] t137625 = true := by
  decide +kernel
def t137624 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t137624_ok : checkTreeNode 11 72 11 [3,1,0,7,0,6,2,10,9,5] [] [] t137624 = true := by
  decide +kernel
def t137623 : CertTree := (.branch false t172666 [(2,t172667),(7,t172668)])
theorem t137623_ok : checkTreeNode 11 72 11 [3,1,0,7,10,6,2,0,9,5] [] [] t137623 = true := by
  dsimp only [t137623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172666_ok,t172667_ok,t172668_ok]
  decide +kernel
def t137622 : CertTree := (.conflictDup 0 3 8 10)
theorem t137622_ok : checkTreeNode 11 72 11 [3,1,10,7,0,6,2,0,9,5] [] [] t137622 = true := by
  decide +kernel
def t137621 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137621_ok : checkTreeNode 11 72 11 [3,1,0,7,0,6,2,0,9,5] [10] [] t137621 = true := by
  decide +kernel
def t137620 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137620_ok : checkTreeNode 11 72 11 [3,1,0,7,0,6,2,9,10,5] [] [] t137620 = true := by
  decide +kernel
def t137619 : CertTree := (.conflictDup 3 5 5 8)
theorem t137619_ok : checkTreeNode 11 72 11 [3,1,0,7,10,6,2,9,0,5] [] [] t137619 = true := by
  decide +kernel
def t137618 : CertTree := (.conflictDup 1 3 6 8)
theorem t137618_ok : checkTreeNode 11 72 11 [3,1,10,7,0,6,2,9,0,5] [] [] t137618 = true := by
  decide +kernel
def t137617 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t137617_ok : checkTreeNode 11 72 11 [3,1,0,7,0,6,2,9,0,5] [10] [] t137617 = true := by
  decide +kernel
def t137616 : CertTree := (.conflictDup 4 6 8 10)
theorem t137616_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,2,0,10,5] [] [] t137616 = true := by
  decide +kernel
def t137615 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137615_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,2,10,0,5] [] [] t137615 = true := by
  decide +kernel
def t137614 : CertTree := (.conflictDup 2 4 4 7)
theorem t137614_ok : checkTreeNode 11 72 11 [3,1,10,7,9,6,2,0,0,5] [] [] t137614 = true := by
  decide +kernel
def t137613 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137613_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,2,0,0,5] [10] [] t137613 = true := by
  decide +kernel
def t98934 : CertTree := (.branch false t137756 [(3,t137757),(5,t137758),(7,t137759)])
theorem t98934_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,2,0,9,3] [] [] t98934 = true := by
  dsimp only [t98934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137756_ok,t137757_ok,t137758_ok,t137759_ok]
  decide +kernel
def t98933 : CertTree := (.conflictDup 0 3 6 8)
theorem t98933_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,2,9,0,3] [] [] t98933 = true := by
  decide +kernel
def t98932 : CertTree := (.conflictDup 0 3 5 7)
theorem t98932_ok : checkTreeNode 11 72 10 [4,1,6,0,8,9,2,0,0,3] [] [] t98932 = true := by
  decide +kernel
def t98931 : CertTree := (.dual 16 [(2,p 0xaaa520e4473143188),(1,p 0x55121071e398a)] [])
theorem t98931_ok : checkTreeNode 11 72 10 [4,1,6,9,8,0,2,0,0,3] [] [] t98931 = true := by
  decide +kernel
def t98930 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t98930_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,2,0,0,3] [9] [] t98930 = true := by
  decide +kernel
def t98858 : CertTree := (.branch false t137670 [(2,t137671),(3,t137672),(7,t137673)])
theorem t98858_ok : checkTreeNode 11 72 10 [3,1,0,0,8,7,2,0,6,5] [] [] t98858 = true := by
  dsimp only [t98858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137670_ok,t137671_ok,t137672_ok,t137673_ok]
  decide +kernel
def t98857 : CertTree := (.branch false t137666 [(2,t137667),(4,t137668),(7,t137669)])
theorem t98857_ok : checkTreeNode 11 72 10 [3,1,0,8,0,7,2,0,6,5] [] [] t98857 = true := by
  dsimp only [t98857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137666_ok,t137667_ok,t137668_ok,t137669_ok]
  decide +kernel
def t98856 : CertTree := (.conflictDup 5 7 8 10)
theorem t98856_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,2,8,6,5] [] [] t98856 = true := by
  decide +kernel
def t98855 : CertTree := (.conflictDup 3 5 6 9)
theorem t98855_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,2,8,6,5] [] [] t98855 = true := by
  decide +kernel
def t98854 : CertTree := (.conflictDup 1 3 6 8)
theorem t98854_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,2,8,6,5] [] [] t98854 = true := by
  decide +kernel
def t98853 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98853_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,2,8,6,5] [9] [] t98853 = true := by
  decide +kernel
def t98852 : CertTree := (.conflictDup 6 8 8 10)
theorem t98852_ok : checkTreeNode 11 72 10 [3,1,0,0,7,8,2,9,6,5] [] [] t98852 = true := by
  decide +kernel
def t98851 : CertTree := (.advance 5 7 t137665)
theorem t98851_ok : checkTreeNode 11 72 10 [3,1,0,9,7,8,2,0,6,5] [] [] t98851 = true := by
  dsimp only [t98851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137665_ok]
  decide +kernel
def t98850 : CertTree := (.conflictDup 1 3 5 7)
theorem t98850_ok : checkTreeNode 11 72 10 [3,1,9,0,7,8,2,0,6,5] [] [] t98850 = true := by
  decide +kernel
def t98849 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t98849_ok : checkTreeNode 11 72 10 [3,1,0,0,7,8,2,0,6,5] [9] [] t98849 = true := by
  decide +kernel
def t98848 : CertTree := (.conflictDup 6 8 8 10)
theorem t98848_ok : checkTreeNode 11 72 10 [3,1,0,8,7,0,2,9,6,5] [] [] t98848 = true := by
  decide +kernel
def t98847 : CertTree := (.conflictDup 5 7 8 10)
theorem t98847_ok : checkTreeNode 11 72 10 [3,1,0,8,7,9,2,0,6,5] [] [] t98847 = true := by
  decide +kernel
def t98846 : CertTree := (.advance 1 3 t137664)
theorem t98846_ok : checkTreeNode 11 72 10 [3,1,9,8,7,0,2,0,6,5] [] [] t98846 = true := by
  dsimp only [t98846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137664_ok]
  decide +kernel
def t98845 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98845_ok : checkTreeNode 11 72 10 [3,1,0,8,7,0,2,0,6,5] [9] [] t98845 = true := by
  decide +kernel
def t98844 : CertTree := (.branch false t137660 [(3,t137661),(5,t137662),(7,t137663)])
theorem t98844_ok : checkTreeNode 11 72 10 [3,1,8,0,7,0,2,0,6,5] [] [] t98844 = true := by
  dsimp only [t98844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137660_ok,t137661_ok,t137662_ok,t137663_ok]
  decide +kernel
def t98843 : CertTree := (.conflictDup 5 7 8 10)
theorem t98843_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,2,8,6,5] [] [] t98843 = true := by
  decide +kernel
def t98842 : CertTree := (.conflictDup 3 5 6 9)
theorem t98842_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,2,8,6,5] [] [] t98842 = true := by
  decide +kernel
def t98841 : CertTree := (.conflictDup 2 4 6 9)
theorem t98841_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,2,8,6,5] [] [] t98841 = true := by
  decide +kernel
def t98840 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98840_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,2,8,6,5] [9] [] t98840 = true := by
  decide +kernel
def t98839 : CertTree := (.conflictDup 6 8 8 10)
theorem t98839_ok : checkTreeNode 11 72 10 [3,1,0,7,0,8,2,9,6,5] [] [] t98839 = true := by
  decide +kernel
def t98838 : CertTree := (.advance 5 7 t137659)
theorem t98838_ok : checkTreeNode 11 72 10 [3,1,0,7,9,8,2,0,6,5] [] [] t98838 = true := by
  dsimp only [t98838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137659_ok]
  decide +kernel
def t98837 : CertTree := (.conflictDup 1 3 5 7)
theorem t98837_ok : checkTreeNode 11 72 10 [3,1,9,7,0,8,2,0,6,5] [] [] t98837 = true := by
  decide +kernel
def t98836 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98836_ok : checkTreeNode 11 72 10 [3,1,0,7,0,8,2,0,6,5] [9] [] t98836 = true := by
  decide +kernel
def t98835 : CertTree := (.conflictDup 6 8 8 10)
theorem t98835_ok : checkTreeNode 11 72 10 [3,1,0,7,8,0,2,9,6,5] [] [] t98835 = true := by
  decide +kernel
def t98834 : CertTree := (.conflictDup 5 7 8 10)
theorem t98834_ok : checkTreeNode 11 72 10 [3,1,0,7,8,9,2,0,6,5] [] [] t98834 = true := by
  decide +kernel
def t98833 : CertTree := (.advance 1 3 t137658)
theorem t98833_ok : checkTreeNode 11 72 10 [3,1,9,7,8,0,2,0,6,5] [] [] t98833 = true := by
  dsimp only [t98833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137658_ok]
  decide +kernel
def t98832 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98832_ok : checkTreeNode 11 72 10 [3,1,0,7,8,0,2,0,6,5] [9] [] t98832 = true := by
  decide +kernel
def t98831 : CertTree := (.branch false t137654 [(2,t137655),(3,t137656),(5,t137657)])
theorem t98831_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,2,6,9,5] [] [] t98831 = true := by
  dsimp only [t98831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137654_ok,t137655_ok,t137656_ok,t137657_ok]
  decide +kernel
def t98830 : CertTree := (.dual 11 [(1,p 0x2a5250292712930f2c518820c2),(1,p 0x15252812938b1c318818c2)] [])
theorem t98830_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,2,6,0,5] [] [] t98830 = true := by
  decide +kernel
def t98829 : CertTree := (.branch false t137650 [(2,t137651),(5,t137652),(8,t137653)])
theorem t98829_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,2,6,0,5] [] [] t98829 = true := by
  dsimp only [t98829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137650_ok,t137651_ok,t137652_ok,t137653_ok]
  decide +kernel
def t98828 : CertTree := (.advance 1 3 t137649)
theorem t98828_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,2,6,0,5] [] [] t98828 = true := by
  dsimp only [t98828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137649_ok]
  decide +kernel
def t98827 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t98827_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,2,6,0,5] [9] [] t98827 = true := by
  decide +kernel
def t98826 : CertTree := (.branch false t137645 [(2,t137646),(4,t137647),(5,t137648)])
theorem t98826_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,2,6,9,5] [] [] t98826 = true := by
  dsimp only [t98826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137645_ok,t137646_ok,t137647_ok,t137648_ok]
  decide +kernel
def t98825 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e25262239482c518820c2),(790,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t98825_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,2,6,0,5] [] [] t98825 = true := by
  decide +kernel
def t98824 : CertTree := (.branch false t137641 [(2,t137642),(5,t137643),(8,t137644)])
theorem t98824_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,2,6,0,5] [] [] t98824 = true := by
  dsimp only [t98824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137641_ok,t137642_ok,t137643_ok,t137644_ok]
  decide +kernel
def t98823 : CertTree := (.dual 6 [(1,p 0x1529281493913c62902946)] [])
theorem t98823_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,2,6,0,5] [] [] t98823 = true := by
  decide +kernel
def t98822 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t98822_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,2,6,0,5] [9] [] t98822 = true := by
  decide +kernel
def t98821 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t98821_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,2,9,7,5] [] [] t98821 = true := by
  decide +kernel
def t98820 : CertTree := (.branch false t137637 [(2,t137638),(3,t137639),(7,t137640)])
theorem t98820_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,2,0,7,5] [] [] t98820 = true := by
  dsimp only [t98820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137637_ok,t137638_ok,t137639_ok,t137640_ok]
  decide +kernel
def t98819 : CertTree := (.branch false t137633 [(2,t137634),(4,t137635),(7,t137636)])
theorem t98819_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,2,0,7,5] [] [] t98819 = true := by
  dsimp only [t98819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137633_ok,t137634_ok,t137635_ok,t137636_ok]
  decide +kernel
def t98818 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t98818_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,2,0,7,5] [] [] t98818 = true := by
  decide +kernel
def t98817 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98817_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,2,0,7,5] [9] [] t98817 = true := by
  decide +kernel
def t98816 : CertTree := (.branch false t137629 [(2,t137630),(3,t137631),(7,t137632)])
theorem t98816_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,2,0,9,5] [] [] t98816 = true := by
  dsimp only [t98816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137629_ok,t137630_ok,t137631_ok,t137632_ok]
  decide +kernel
def t98815 : CertTree := (.dual 9 [(1,p 0x2a5250292712930f24418820c2),(1,p 0x14948b1c318818c2)] [])
theorem t98815_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,2,9,0,5] [] [] t98815 = true := by
  decide +kernel
def t98814 : CertTree := (.branch false t137625 [(2,t137626),(7,t137627),(8,t137628)])
theorem t98814_ok : checkTreeNode 11 72 10 [3,1,0,9,7,6,2,0,0,5] [] [] t98814 = true := by
  dsimp only [t98814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137625_ok,t137626_ok,t137627_ok,t137628_ok]
  decide +kernel
def t98813 : CertTree := (.conflictDup 0 3 4 6)
theorem t98813_ok : checkTreeNode 11 72 10 [3,1,9,0,7,6,2,0,0,5] [] [] t98813 = true := by
  decide +kernel
def t98812 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t98812_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,2,0,0,5] [9] [] t98812 = true := by
  decide +kernel
def t98811 : CertTree := (.branch false t137621 [(2,t137622),(4,t137623),(7,t137624)])
theorem t98811_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,2,0,9,5] [] [] t98811 = true := by
  dsimp only [t98811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137621_ok,t137622_ok,t137623_ok,t137624_ok]
  decide +kernel
def t98810 : CertTree := (.branch false t137617 [(2,t137618),(4,t137619),(8,t137620)])
theorem t98810_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,2,9,0,5] [] [] t98810 = true := by
  dsimp only [t98810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137617_ok,t137618_ok,t137619_ok,t137620_ok]
  decide +kernel
def t98809 : CertTree := (.branch false t137613 [(2,t137614),(7,t137615),(8,t137616)])
theorem t98809_ok : checkTreeNode 11 72 10 [3,1,0,7,9,6,2,0,0,5] [] [] t98809 = true := by
  dsimp only [t98809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137613_ok,t137614_ok,t137615_ok,t137616_ok]
  decide +kernel
def t98808 : CertTree := (.dual 10001 [(1667,p 0xaa2420e21061e2948),(1666,p 0x1544841c294a),(1667,p 0x548420294a)] [])
theorem t98808_ok : checkTreeNode 11 72 10 [3,1,9,7,0,6,2,0,0,5] [] [] t98808 = true := by
  decide +kernel
def t98807 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98807_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,2,0,0,5] [9] [] t98807 = true := by
  decide +kernel
def t60871 : CertTree := (.conflictDup 0 3 8 10)
theorem t60871_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,2,0,8,3] [] [] t60871 = true := by
  decide +kernel
def t60870 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t60870_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,2,8,0,3] [] [] t60870 = true := by
  decide +kernel
def t60869 : CertTree := (.dual 10001 [(1429,p 0x551210710830f2c420c2104),(2857,p 0x5512107162108),(1428,p 0x2529162108)] [])
theorem t60869_ok : checkTreeNode 11 72 9 [4,1,6,0,0,8,2,0,0,3] [] [] t60869 = true := by
  decide +kernel
def t60868 : CertTree := (.branch false t98930 [(3,t98931),(5,t98932),(7,t98933),(8,t98934)])
theorem t60868_ok : checkTreeNode 11 72 9 [4,1,6,0,8,0,2,0,0,3] [] [] t60868 = true := by
  dsimp only [t60868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98930_ok,t98931_ok,t98932_ok,t98933_ok,t98934_ok]
  decide +kernel
def t60867 : CertTree := (.dual 2 [(1,p 0x55121071e294a)] [])
theorem t60867_ok : checkTreeNode 11 72 9 [4,1,6,8,0,0,2,0,0,3] [] [] t60867 = true := by
  decide +kernel
def t60866 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t60866_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,2,0,0,3] [8] [] t60866 = true := by
  decide +kernel
def t60785 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t60785_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,2,8,6,5] [] [] t60785 = true := by
  decide +kernel
def t60784 : CertTree := (.advance 5 7 t98858)
theorem t60784_ok : checkTreeNode 11 72 9 [3,1,0,0,8,7,2,0,6,5] [] [] t60784 = true := by
  dsimp only [t60784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98858_ok]
  decide +kernel
def t60783 : CertTree := (.advance 5 7 t98857)
theorem t60783_ok : checkTreeNode 11 72 9 [3,1,0,8,0,7,2,0,6,5] [] [] t60783 = true := by
  dsimp only [t60783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98857_ok]
  decide +kernel
def t60782 : CertTree := (.conflictDup 1 3 5 7)
theorem t60782_ok : checkTreeNode 11 72 9 [3,1,8,0,0,7,2,0,6,5] [] [] t60782 = true := by
  decide +kernel
def t60781 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t60781_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,2,0,6,5] [8] [] t60781 = true := by
  decide +kernel
def t60780 : CertTree := (.branch false t98853 [(2,t98854),(3,t98855),(5,t98856)])
theorem t60780_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,2,8,6,5] [] [] t60780 = true := by
  dsimp only [t60780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98853_ok,t98854_ok,t98855_ok,t98856_ok]
  decide +kernel
def t60779 : CertTree := (.branch false t98849 [(2,t98850),(3,t98851),(7,t98852)])
theorem t60779_ok : checkTreeNode 11 72 9 [3,1,0,0,7,8,2,0,6,5] [] [] t60779 = true := by
  dsimp only [t60779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98849_ok,t98850_ok,t98851_ok,t98852_ok]
  decide +kernel
def t60778 : CertTree := (.branch false t98845 [(2,t98846),(5,t98847),(7,t98848)])
theorem t60778_ok : checkTreeNode 11 72 9 [3,1,0,8,7,0,2,0,6,5] [] [] t60778 = true := by
  dsimp only [t60778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98845_ok,t98846_ok,t98847_ok,t98848_ok]
  decide +kernel
def t60777 : CertTree := (.advance 1 3 t98844)
theorem t60777_ok : checkTreeNode 11 72 9 [3,1,8,0,7,0,2,0,6,5] [] [] t60777 = true := by
  dsimp only [t60777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98844_ok]
  decide +kernel
def t60776 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60776_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,2,0,6,5] [8] [] t60776 = true := by
  decide +kernel
def t60775 : CertTree := (.branch false t98840 [(2,t98841),(4,t98842),(5,t98843)])
theorem t60775_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,2,8,6,5] [] [] t60775 = true := by
  dsimp only [t60775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98840_ok,t98841_ok,t98842_ok,t98843_ok]
  decide +kernel
def t60774 : CertTree := (.branch false t98836 [(2,t98837),(4,t98838),(7,t98839)])
theorem t60774_ok : checkTreeNode 11 72 9 [3,1,0,7,0,8,2,0,6,5] [] [] t60774 = true := by
  dsimp only [t60774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98836_ok,t98837_ok,t98838_ok,t98839_ok]
  decide +kernel
def t60773 : CertTree := (.branch false t98832 [(2,t98833),(5,t98834),(7,t98835)])
theorem t60773_ok : checkTreeNode 11 72 9 [3,1,0,7,8,0,2,0,6,5] [] [] t60773 = true := by
  dsimp only [t60773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98832_ok,t98833_ok,t98834_ok,t98835_ok]
  decide +kernel
def t60772 : CertTree := (.dual 10000 [(3333,p 0x4c841c7962948),(3334,p 0x1a294a)] [])
theorem t60772_ok : checkTreeNode 11 72 9 [3,1,8,7,0,0,2,0,6,5] [] [] t60772 = true := by
  decide +kernel
def t60771 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60771_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,2,0,6,5] [8] [] t60771 = true := by
  decide +kernel
def t60770 : CertTree := (.branch false t98827 [(2,t98828),(3,t98829),(5,t98830),(8,t98831)])
theorem t60770_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,2,6,0,5] [] [] t60770 = true := by
  dsimp only [t60770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98827_ok,t98828_ok,t98829_ok,t98830_ok,t98831_ok]
  decide +kernel
def t60769 : CertTree := (.branch false t98822 [(2,t98823),(4,t98824),(5,t98825),(8,t98826)])
theorem t60769_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,2,6,0,5] [] [] t60769 = true := by
  dsimp only [t60769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98822_ok,t98823_ok,t98824_ok,t98825_ok,t98826_ok]
  decide +kernel
def t60768 : CertTree := (.branch false t98817 [(2,t98818),(3,t98819),(4,t98820),(7,t98821)])
theorem t60768_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,2,0,7,5] [] [] t60768 = true := by
  dsimp only [t60768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98817_ok,t98818_ok,t98819_ok,t98820_ok,t98821_ok]
  decide +kernel
def t60767 : CertTree := (.branch false t98812 [(2,t98813),(3,t98814),(7,t98815),(8,t98816)])
theorem t60767_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,2,0,0,5] [] [] t60767 = true := by
  dsimp only [t60767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98812_ok,t98813_ok,t98814_ok,t98815_ok,t98816_ok]
  decide +kernel
def t60766 : CertTree := (.branch false t98807 [(2,t98808),(4,t98809),(7,t98810),(8,t98811)])
theorem t60766_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,2,0,0,5] [] [] t60766 = true := by
  dsimp only [t60766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98807_ok,t98808_ok,t98809_ok,t98810_ok,t98811_ok]
  decide +kernel
def t31076 : CertTree := (.branch false t60866 [(3,t60867),(4,t60868),(5,t60869),(7,t60870),(8,t60871)])
theorem t31076_ok : checkTreeNode 11 72 8 [4,1,6,0,0,0,2,0,0,3] [] [] t31076 = true := by
  dsimp only [t31076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60866_ok,t60867_ok,t60868_ok,t60869_ok,t60870_ok,t60871_ok]
  decide +kernel
def t31022 : CertTree := (.dual 5 [(1,p 0x113cb24418818c2),(1,p 0x162108)] [])
theorem t31022_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,2,7,6,5] [] [] t31022 = true := by
  decide +kernel
def t31021 : CertTree := (.branch false t60781 [(2,t60782),(3,t60783),(4,t60784),(7,t60785)])
theorem t31021_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,2,0,6,5] [] [] t31021 = true := by
  dsimp only [t31021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60781_ok,t60782_ok,t60783_ok,t60784_ok,t60785_ok]
  decide +kernel
def t31020 : CertTree := (.branch false t60776 [(2,t60777),(3,t60778),(5,t60779),(7,t60780)])
theorem t31020_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,2,0,6,5] [] [] t31020 = true := by
  dsimp only [t31020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60776_ok,t60777_ok,t60778_ok,t60779_ok,t60780_ok]
  decide +kernel
def t31019 : CertTree := (.branch false t60771 [(2,t60772),(4,t60773),(5,t60774),(7,t60775)])
theorem t31019_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,2,0,6,5] [] [] t31019 = true := by
  dsimp only [t31019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60771_ok,t60772_ok,t60773_ok,t60774_ok,t60775_ok]
  decide +kernel
def t31018 : CertTree := (.conflictDup 0 3 8 10)
theorem t31018_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,2,0,6,5] [] [] t31018 = true := by
  decide +kernel
def t31017 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t31017_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,2,0,6,5] [7] [] t31017 = true := by
  decide +kernel
def t31016 : CertTree := (.dual 5 [(1,p 0x113cb24418818c2),(1,p 0x162108)] [])
theorem t31016_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,2,6,7,5] [] [] t31016 = true := by
  decide +kernel
def t31015 : CertTree := (.dual 10003 [(408,p 0xa94940a49c4a4c44f2c518820c2),(1021,p 0xa94940a49c4a4c44d24418820c2),(204,p 0x294a1c318818c2)] [])
theorem t31015_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,2,6,0,5] [] [] t31015 = true := by
  decide +kernel
def t31014 : CertTree := (.advance 6 8 t60770)
theorem t31014_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,2,6,0,5] [] [] t31014 = true := by
  dsimp only [t31014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60770_ok]
  decide +kernel
def t31013 : CertTree := (.advance 6 8 t60769)
theorem t31013_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,2,6,0,5] [] [] t31013 = true := by
  dsimp only [t31013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60769_ok]
  decide +kernel
def t31012 : CertTree := (.conflictDup 1 3 6 8)
theorem t31012_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,2,6,0,5] [] [] t31012 = true := by
  decide +kernel
def t31011 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t31011_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,2,6,0,5] [7] [] t31011 = true := by
  decide +kernel
def t31010 : CertTree := (.advance 5 7 t60768)
theorem t31010_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,2,0,7,5] [] [] t31010 = true := by
  dsimp only [t31010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60768_ok]
  decide +kernel
def t31009 : CertTree := (.dual 10003 [(408,p 0xa94940a49c4a4c44f2c518820c2),(1021,p 0xa94940a49c4a4c44d24418820c2),(204,p 0x294a1c318818c2)] [])
theorem t31009_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,2,7,0,5] [] [] t31009 = true := by
  decide +kernel
def t31008 : CertTree := (.advance 5 7 t60767)
theorem t31008_ok : checkTreeNode 11 72 8 [3,1,0,0,7,6,2,0,0,5] [] [] t31008 = true := by
  dsimp only [t31008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60767_ok]
  decide +kernel
def t31007 : CertTree := (.advance 5 7 t60766)
theorem t31007_ok : checkTreeNode 11 72 8 [3,1,0,7,0,6,2,0,0,5] [] [] t31007 = true := by
  dsimp only [t31007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60766_ok]
  decide +kernel
def t31006 : CertTree := (.conflictDup 1 3 5 7)
theorem t31006_ok : checkTreeNode 11 72 8 [3,1,7,0,0,6,2,0,0,5] [] [] t31006 = true := by
  decide +kernel
def t31005 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t31005_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,2,0,0,5] [7] [] t31005 = true := by
  decide +kernel
def t12997 : CertTree := (.advance 1 3 t31076)
theorem t12997_ok : checkTreeNode 11 72 7 [4,1,6,0,0,0,2,0,0,3] [] [] t12997 = true := by
  dsimp only [t12997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31076_ok]
  decide +kernel
def t12996 : CertTree := (.dual 30 [(1,p 0x2aa94839544f34518828c2),(2,p 0x2aa9483913cd2c418820c2),(2,p 0xa94840f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t12996_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,2,0,0,3] [6] [] t12996 = true := by
  decide +kernel
def t12940 : CertTree := (.branch false t31017 [(2,t31018),(3,t31019),(4,t31020),(5,t31021),(7,t31022)])
theorem t12940_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,2,0,6,5] [] [] t12940 = true := by
  dsimp only [t12940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31017_ok,t31018_ok,t31019_ok,t31020_ok,t31021_ok,t31022_ok]
  decide +kernel
def t12939 : CertTree := (.branch false t31011 [(2,t31012),(3,t31013),(4,t31014),(5,t31015),(8,t31016)])
theorem t12939_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,2,6,0,5] [] [] t12939 = true := by
  dsimp only [t12939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31011_ok,t31012_ok,t31013_ok,t31014_ok,t31015_ok,t31016_ok]
  decide +kernel
def t12938 : CertTree := (.branch false t31005 [(2,t31006),(3,t31007),(4,t31008),(7,t31009),(8,t31010)])
theorem t12938_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,2,0,0,5] [] [] t12938 = true := by
  dsimp only [t12938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31005_ok,t31006_ok,t31007_ok,t31008_ok,t31009_ok,t31010_ok]
  decide +kernel
end Pure11L72
