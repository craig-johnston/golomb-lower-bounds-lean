import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227763 : CertTree := (.conflictDup 4 7 7 10)
theorem t227763_ok : checkTreeNode 11 72 16 [3,1,9,12,5,11,7,15,6,2] [14] [] t227763 = true := by
  decide +kernel
def t227762 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227762_ok : checkTreeNode 11 72 16 [3,1,9,12,5,11,7,0,6,2] [15,14] [] t227762 = true := by
  decide +kernel
def t227761 : CertTree := (.conflictDup 2 4 7 10)
theorem t227761_ok : checkTreeNode 11 72 16 [3,1,10,13,5,7,9,15,6,2] [] [] t227761 = true := by
  decide +kernel
def t227760 : CertTree := (.dual 1 [] [])
theorem t227760_ok : checkTreeNode 11 72 16 [3,1,10,13,5,7,9,0,6,2] [15] [] t227760 = true := by
  decide +kernel
def t224444 : CertTree := (.conflictDup 1 4 7 10)
theorem t224444_ok : checkTreeNode 11 72 15 [3,1,9,12,5,11,7,14,6,2] [] [] t224444 = true := by
  decide +kernel
def t224443 : CertTree := (.branch false t227762 [(7,t227763)])
theorem t224443_ok : checkTreeNode 11 72 15 [3,1,9,12,5,11,7,0,6,2] [14] [] t224443 = true := by
  dsimp only [t224443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227762_ok,t227763_ok]
  decide +kernel
def t224442 : CertTree := (.conflictDup 0 4 6 10)
theorem t224442_ok : checkTreeNode 11 72 15 [3,1,14,10,5,7,9,11,6,2] [13] [] t224442 = true := by
  decide +kernel
def t224441 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224441_ok : checkTreeNode 11 72 15 [3,1,0,10,5,7,9,11,6,2] [14,13] [] t224441 = true := by
  decide +kernel
def t224440 : CertTree := (.branch false t227760 [(7,t227761)])
theorem t224440_ok : checkTreeNode 11 72 15 [3,1,10,13,5,7,9,0,6,2] [] [] t224440 = true := by
  dsimp only [t224440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227760_ok,t227761_ok]
  decide +kernel
def t224439 : CertTree := (.conflictDup 1 3 7 9)
theorem t224439_ok : checkTreeNode 11 72 15 [3,1,14,7,5,11,10,9,6,2] [13] [] t224439 = true := by
  decide +kernel
def t224438 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224438_ok : checkTreeNode 11 72 15 [3,1,0,7,5,11,10,9,6,2] [14,13] [] t224438 = true := by
  decide +kernel
def t216844 : CertTree := (.conflictDup 0 4 6 10)
theorem t216844_ok : checkTreeNode 11 72 14 [3,1,13,10,5,9,7,12,6,2] [11] [] t216844 = true := by
  decide +kernel
def t216843 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216843_ok : checkTreeNode 11 72 14 [3,1,0,10,5,9,7,12,6,2] [13,11] [] t216843 = true := by
  decide +kernel
def t216842 : CertTree := (.conflictDup 2 5 6 10)
theorem t216842_ok : checkTreeNode 11 72 14 [3,1,13,9,5,10,7,12,6,2] [11] [] t216842 = true := by
  decide +kernel
def t216841 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216841_ok : checkTreeNode 11 72 14 [3,1,0,9,5,10,7,12,6,2] [13,11] [] t216841 = true := by
  decide +kernel
def t216840 : CertTree := (.branch false t224443 [(7,t224444)])
theorem t216840_ok : checkTreeNode 11 72 14 [3,1,9,12,5,11,7,0,6,2] [] [] t216840 = true := by
  dsimp only [t216840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224443_ok,t224444_ok]
  decide +kernel
def t216839 : CertTree := (.conflictDup 0 3 7 9)
theorem t216839_ok : checkTreeNode 11 72 14 [3,1,13,10,5,7,9,11,6,2] [] [] t216839 = true := by
  decide +kernel
def t216838 : CertTree := (.branch false t224441 [(2,t224442)])
theorem t216838_ok : checkTreeNode 11 72 14 [3,1,0,10,5,7,9,11,6,2] [13] [] t216838 = true := by
  dsimp only [t216838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224441_ok,t224442_ok]
  decide +kernel
def t216837 : CertTree := (.conflictDup 4 7 7 10)
theorem t216837_ok : checkTreeNode 11 72 14 [3,1,0,10,5,7,9,13,6,2] [11] [] t216837 = true := by
  decide +kernel
def t216836 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216836_ok : checkTreeNode 11 72 14 [3,1,13,10,5,7,9,0,6,2] [11] [] t216836 = true := by
  decide +kernel
def t216835 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216835_ok : checkTreeNode 11 72 14 [3,1,0,10,5,7,9,0,6,2] [13,11] [] t216835 = true := by
  decide +kernel
def t216834 : CertTree := (.conflictDup 4 7 7 10)
theorem t216834_ok : checkTreeNode 11 72 14 [3,1,10,0,5,7,9,13,6,2] [] [] t216834 = true := by
  decide +kernel
def t216833 : CertTree := (.advance 0 3 t224440)
theorem t216833_ok : checkTreeNode 11 72 14 [3,1,10,13,5,7,9,0,6,2] [] [] t216833 = true := by
  dsimp only [t216833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224440_ok]
  decide +kernel
def t216832 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216832_ok : checkTreeNode 11 72 14 [3,1,10,0,5,7,9,0,6,2] [13] [] t216832 = true := by
  decide +kernel
def t216831 : CertTree := (.conflictDup 3 6 7 10)
theorem t216831_ok : checkTreeNode 11 72 14 [3,1,0,9,5,7,10,13,6,2] [11] [] t216831 = true := by
  decide +kernel
def t216830 : CertTree := (.conflictDup 0 3 5 7)
theorem t216830_ok : checkTreeNode 11 72 14 [3,1,13,9,5,7,10,0,6,2] [11] [] t216830 = true := by
  decide +kernel
def t216829 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216829_ok : checkTreeNode 11 72 14 [3,1,0,9,5,7,10,0,6,2] [13,11] [] t216829 = true := by
  decide +kernel
def t216828 : CertTree := (.conflictDup 0 3 7 10)
theorem t216828_ok : checkTreeNode 11 72 14 [3,1,13,7,5,11,10,9,6,2] [] [] t216828 = true := by
  decide +kernel
def t216827 : CertTree := (.branch false t224438 [(2,t224439)])
theorem t216827_ok : checkTreeNode 11 72 14 [3,1,0,7,5,11,10,9,6,2] [13] [] t216827 = true := by
  dsimp only [t216827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224438_ok,t224439_ok]
  decide +kernel
def t216826 : CertTree := (.conflictDup 5 7 7 9)
theorem t216826_ok : checkTreeNode 11 72 14 [3,1,0,7,5,10,9,13,6,2] [11] [] t216826 = true := by
  decide +kernel
def t216825 : CertTree := (.conflictDup 0 4 4 7)
theorem t216825_ok : checkTreeNode 11 72 14 [3,1,13,7,5,10,9,0,6,2] [11] [] t216825 = true := by
  decide +kernel
def t216824 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216824_ok : checkTreeNode 11 72 14 [3,1,0,7,5,10,9,0,6,2] [13,11] [] t216824 = true := by
  decide +kernel
def t216823 : CertTree := (.conflictDup 0 4 7 10)
theorem t216823_ok : checkTreeNode 11 72 14 [3,1,10,7,5,0,9,13,6,2] [] [] t216823 = true := by
  decide +kernel
def t216822 : CertTree := (.conflictDup 2 5 5 7)
theorem t216822_ok : checkTreeNode 11 72 14 [3,1,10,7,5,13,9,0,6,2] [] [] t216822 = true := by
  decide +kernel
def t216821 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t216821_ok : checkTreeNode 11 72 14 [3,1,10,7,5,0,9,0,6,2] [13] [] t216821 = true := by
  decide +kernel
def t216820 : CertTree := (.conflictDup 3 6 7 10)
theorem t216820_ok : checkTreeNode 11 72 14 [3,1,0,7,5,9,10,13,6,2] [11] [] t216820 = true := by
  decide +kernel
def t216819 : CertTree := (.conflictDup 0 4 4 7)
theorem t216819_ok : checkTreeNode 11 72 14 [3,1,13,7,5,9,10,0,6,2] [11] [] t216819 = true := by
  decide +kernel
def t216818 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216818_ok : checkTreeNode 11 72 14 [3,1,0,7,5,9,10,0,6,2] [13,11] [] t216818 = true := by
  decide +kernel
def t201219 : CertTree := (.conflictDup 5 7 8 10)
theorem t201219_ok : checkTreeNode 11 72 13 [3,1,6,0,11,5,9,8,12,2] [] [] t201219 = true := by
  decide +kernel
def t201218 : CertTree := (.conflictDup 0 4 5 8)
theorem t201218_ok : checkTreeNode 11 72 13 [3,1,6,12,11,5,9,8,0,2] [] [] t201218 = true := by
  decide +kernel
def t201217 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t201217_ok : checkTreeNode 11 72 13 [3,1,6,0,11,5,9,8,0,2] [12] [] t201217 = true := by
  decide +kernel
def t201216 : CertTree := (.conflictDup 4 6 8 10)
theorem t201216_ok : checkTreeNode 11 72 13 [3,1,6,0,9,5,11,8,12,2] [] [] t201216 = true := by
  decide +kernel
def t201215 : CertTree := (.conflictDup 1 4 6 8)
theorem t201215_ok : checkTreeNode 11 72 13 [3,1,6,12,9,5,11,8,0,2] [] [] t201215 = true := by
  decide +kernel
def t201214 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t201214_ok : checkTreeNode 11 72 13 [3,1,6,0,9,5,11,8,0,2] [12] [] t201214 = true := by
  decide +kernel
def t201213 : CertTree := (.conflictDup 4 6 8 10)
theorem t201213_ok : checkTreeNode 11 72 13 [3,1,6,11,9,5,0,8,12,2] [] [] t201213 = true := by
  decide +kernel
def t201212 : CertTree := (.conflictDup 3 5 6 8)
theorem t201212_ok : checkTreeNode 11 72 13 [3,1,6,11,9,5,12,8,0,2] [] [] t201212 = true := by
  decide +kernel
def t201211 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t201211_ok : checkTreeNode 11 72 13 [3,1,6,11,9,5,0,8,0,2] [12] [] t201211 = true := by
  decide +kernel
def t201210 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201210_ok : checkTreeNode 11 72 13 [3,1,6,0,11,5,8,9,12,2] [] [] t201210 = true := by
  decide +kernel
def t201209 : CertTree := (.conflictDup 0 4 5 8)
theorem t201209_ok : checkTreeNode 11 72 13 [3,1,6,12,11,5,8,9,0,2] [] [] t201209 = true := by
  decide +kernel
def t201208 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201208_ok : checkTreeNode 11 72 13 [3,1,6,0,11,5,8,9,0,2] [12] [] t201208 = true := by
  decide +kernel
def t201207 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201207_ok : checkTreeNode 11 72 13 [3,1,6,0,8,5,11,9,12,2] [] [] t201207 = true := by
  decide +kernel
def t201206 : CertTree := (.conflictDup 3 5 6 8)
theorem t201206_ok : checkTreeNode 11 72 13 [3,1,6,12,8,5,11,9,0,2] [] [] t201206 = true := by
  decide +kernel
def t201205 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201205_ok : checkTreeNode 11 72 13 [3,1,6,0,8,5,11,9,0,2] [12] [] t201205 = true := by
  decide +kernel
def t201204 : CertTree := (.conflictDup 0 4 7 9)
theorem t201204_ok : checkTreeNode 11 72 13 [3,1,6,11,8,5,0,9,12,2] [] [] t201204 = true := by
  decide +kernel
def t201203 : CertTree := (.conflictDup 0 4 6 8)
theorem t201203_ok : checkTreeNode 11 72 13 [3,1,6,11,8,5,12,9,0,2] [] [] t201203 = true := by
  decide +kernel
def t201202 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t201202_ok : checkTreeNode 11 72 13 [3,1,6,11,8,5,0,9,0,2] [12] [] t201202 = true := by
  decide +kernel
def t201201 : CertTree := (.conflictDup 4 6 7 10)
theorem t201201_ok : checkTreeNode 11 72 13 [3,1,10,0,5,12,7,9,6,2] [] [] t201201 = true := by
  decide +kernel
def t201200 : CertTree := (.conflictDup 3 5 7 10)
theorem t201200_ok : checkTreeNode 11 72 13 [3,1,10,12,5,0,7,9,6,2] [] [] t201200 = true := by
  decide +kernel
def t201199 : CertTree := (.dual 10000 [(294,p 0x3c731458a41852082102),(1471,p 0x1e398a2c420c2104),(588,p 0x1e318a24420c2104),(294,p 0x63182108),(882,p 0x318c)] [])
theorem t201199_ok : checkTreeNode 11 72 13 [3,1,10,0,5,0,7,9,6,2] [12] [] t201199 = true := by
  decide +kernel
def t201198 : CertTree := (.branch false t216843 [(2,t216844)])
theorem t201198_ok : checkTreeNode 11 72 13 [3,1,0,10,5,9,7,12,6,2] [11] [] t201198 = true := by
  dsimp only [t201198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216843_ok,t216844_ok]
  decide +kernel
def t201197 : CertTree := (.conflictDup 0 3 5 7)
theorem t201197_ok : checkTreeNode 11 72 13 [3,1,12,10,5,9,7,0,6,2] [11] [] t201197 = true := by
  decide +kernel
def t201196 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201196_ok : checkTreeNode 11 72 13 [3,1,0,10,5,9,7,0,6,2] [12,11] [] t201196 = true := by
  decide +kernel
def t201195 : CertTree := (.conflictDup 4 6 6 8)
theorem t201195_ok : checkTreeNode 11 72 13 [3,1,0,9,5,12,7,10,6,2] [11] [] t201195 = true := by
  decide +kernel
def t201194 : CertTree := (.conflictDup 0 3 7 9)
theorem t201194_ok : checkTreeNode 11 72 13 [3,1,12,9,5,0,7,10,6,2] [11] [] t201194 = true := by
  decide +kernel
def t201193 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201193_ok : checkTreeNode 11 72 13 [3,1,0,9,5,0,7,10,6,2] [12,11] [] t201193 = true := by
  decide +kernel
def t201192 : CertTree := (.branch false t216841 [(2,t216842)])
theorem t201192_ok : checkTreeNode 11 72 13 [3,1,0,9,5,10,7,12,6,2] [11] [] t201192 = true := by
  dsimp only [t201192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216841_ok,t216842_ok]
  decide +kernel
def t201191 : CertTree := (.conflictDup 1 4 4 7)
theorem t201191_ok : checkTreeNode 11 72 13 [3,1,12,9,5,10,7,0,6,2] [11] [] t201191 = true := by
  decide +kernel
def t201190 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201190_ok : checkTreeNode 11 72 13 [3,1,0,9,5,10,7,0,6,2] [12,11] [] t201190 = true := by
  decide +kernel
def t201189 : CertTree := (.conflictDup 5 7 7 10)
theorem t201189_ok : checkTreeNode 11 72 13 [3,1,0,9,5,12,7,11,6,2] [10] [] t201189 = true := by
  decide +kernel
def t201188 : CertTree := (.conflictDup 2 5 6 10)
theorem t201188_ok : checkTreeNode 11 72 13 [3,1,12,9,5,0,7,11,6,2] [10] [] t201188 = true := by
  decide +kernel
def t201187 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201187_ok : checkTreeNode 11 72 13 [3,1,0,9,5,0,7,11,6,2] [12,10] [] t201187 = true := by
  decide +kernel
def t201186 : CertTree := (.conflictDup 5 7 7 9)
theorem t201186_ok : checkTreeNode 11 72 13 [3,1,0,9,5,11,7,12,6,2] [10] [] t201186 = true := by
  decide +kernel
def t201185 : CertTree := (.conflictDup 0 3 4 6)
theorem t201185_ok : checkTreeNode 11 72 13 [3,1,12,9,5,11,7,0,6,2] [10] [] t201185 = true := by
  decide +kernel
def t201184 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201184_ok : checkTreeNode 11 72 13 [3,1,0,9,5,11,7,0,6,2] [12,10] [] t201184 = true := by
  decide +kernel
def t201183 : CertTree := (.conflictDup 5 7 7 10)
theorem t201183_ok : checkTreeNode 11 72 13 [3,1,9,0,5,12,7,11,6,2] [] [] t201183 = true := by
  decide +kernel
def t201182 : CertTree := (.conflictDup 3 5 7 9)
theorem t201182_ok : checkTreeNode 11 72 13 [3,1,9,12,5,0,7,11,6,2] [] [] t201182 = true := by
  decide +kernel
def t201181 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t201181_ok : checkTreeNode 11 72 13 [3,1,9,0,5,0,7,11,6,2] [12] [] t201181 = true := by
  decide +kernel
def t201180 : CertTree := (.conflictDup 5 7 7 9)
theorem t201180_ok : checkTreeNode 11 72 13 [3,1,9,0,5,11,7,12,6,2] [] [] t201180 = true := by
  decide +kernel
def t201179 : CertTree := (.advance 0 3 t216840)
theorem t201179_ok : checkTreeNode 11 72 13 [3,1,9,12,5,11,7,0,6,2] [] [] t201179 = true := by
  dsimp only [t201179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216840_ok]
  decide +kernel
def t201178 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t201178_ok : checkTreeNode 11 72 13 [3,1,9,0,5,11,7,0,6,2] [12] [] t201178 = true := by
  decide +kernel
def t201177 : CertTree := (.conflictDup 2 4 7 10)
theorem t201177_ok : checkTreeNode 11 72 13 [3,1,9,11,5,0,7,12,6,2] [] [] t201177 = true := by
  decide +kernel
def t201176 : CertTree := (.conflictDup 0 4 4 7)
theorem t201176_ok : checkTreeNode 11 72 13 [3,1,9,11,5,12,7,0,6,2] [] [] t201176 = true := by
  decide +kernel
def t201175 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t201175_ok : checkTreeNode 11 72 13 [3,1,9,11,5,0,7,0,6,2] [12] [] t201175 = true := by
  decide +kernel
def t201174 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t201174_ok : checkTreeNode 11 72 13 [3,1,0,11,5,10,7,12,6,2] [9] [] t201174 = true := by
  decide +kernel
def t201173 : CertTree := (.conflictDup 0 3 3 5)
theorem t201173_ok : checkTreeNode 11 72 13 [3,1,12,11,5,10,7,0,6,2] [9] [] t201173 = true := by
  decide +kernel
def t201172 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201172_ok : checkTreeNode 11 72 13 [3,1,0,11,5,10,7,0,6,2] [12,9] [] t201172 = true := by
  decide +kernel
def t201171 : CertTree := (.conflictDup 5 7 7 9)
theorem t201171_ok : checkTreeNode 11 72 13 [3,1,0,10,5,11,7,12,6,2] [9] [] t201171 = true := by
  decide +kernel
def t201170 : CertTree := (.conflictDup 1 4 4 7)
theorem t201170_ok : checkTreeNode 11 72 13 [3,1,12,10,5,11,7,0,6,2] [9] [] t201170 = true := by
  decide +kernel
def t201169 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201169_ok : checkTreeNode 11 72 13 [3,1,0,10,5,11,7,0,6,2] [12,9] [] t201169 = true := by
  decide +kernel
def t201168 : CertTree := (.branch false t216838 [(2,t216839)])
theorem t201168_ok : checkTreeNode 11 72 13 [3,1,0,10,5,7,9,11,6,2] [] [] t201168 = true := by
  dsimp only [t201168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216838_ok,t216839_ok]
  decide +kernel
def t201167 : CertTree := (.branch false t216835 [(2,t216836),(7,t216837)])
theorem t201167_ok : checkTreeNode 11 72 13 [3,1,0,10,5,7,9,0,6,2] [11] [] t201167 = true := by
  dsimp only [t201167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216835_ok,t216836_ok,t216837_ok]
  decide +kernel
def t201166 : CertTree := (.branch false t216832 [(3,t216833),(7,t216834)])
theorem t201166_ok : checkTreeNode 11 72 13 [3,1,10,0,5,7,9,0,6,2] [] [] t201166 = true := by
  dsimp only [t201166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216832_ok,t216833_ok,t216834_ok]
  decide +kernel
def t201165 : CertTree := (.branch false t216829 [(2,t216830),(7,t216831)])
theorem t201165_ok : checkTreeNode 11 72 13 [3,1,0,9,5,7,10,0,6,2] [11] [] t201165 = true := by
  dsimp only [t201165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216829_ok,t216830_ok,t216831_ok]
  decide +kernel
def t201164 : CertTree := (.branch false t216827 [(2,t216828)])
theorem t201164_ok : checkTreeNode 11 72 13 [3,1,0,7,5,11,10,9,6,2] [] [] t201164 = true := by
  dsimp only [t201164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216827_ok,t216828_ok]
  decide +kernel
def t201163 : CertTree := (.branch false t216824 [(2,t216825),(7,t216826)])
theorem t201163_ok : checkTreeNode 11 72 13 [3,1,0,7,5,10,9,0,6,2] [11] [] t201163 = true := by
  dsimp only [t201163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216824_ok,t216825_ok,t216826_ok]
  decide +kernel
def t201162 : CertTree := (.branch false t216821 [(5,t216822),(7,t216823)])
theorem t201162_ok : checkTreeNode 11 72 13 [3,1,10,7,5,0,9,0,6,2] [] [] t201162 = true := by
  dsimp only [t201162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216821_ok,t216822_ok,t216823_ok]
  decide +kernel
def t201161 : CertTree := (.branch false t216818 [(2,t216819),(7,t216820)])
theorem t201161_ok : checkTreeNode 11 72 13 [3,1,0,7,5,9,10,0,6,2] [11] [] t201161 = true := by
  dsimp only [t201161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216818_ok,t216819_ok,t216820_ok]
  decide +kernel
def t174663 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t174663_ok : checkTreeNode 11 72 12 [3,1,6,0,0,5,9,8,11,2] [] [] t174663 = true := by
  decide +kernel
def t174662 : CertTree := (.branch false t201217 [(3,t201218),(8,t201219)])
theorem t174662_ok : checkTreeNode 11 72 12 [3,1,6,0,11,5,9,8,0,2] [] [] t174662 = true := by
  dsimp only [t174662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201217_ok,t201218_ok,t201219_ok]
  decide +kernel
def t174661 : CertTree := (.conflictDup 2 4 6 8)
theorem t174661_ok : checkTreeNode 11 72 12 [3,1,6,11,0,5,9,8,0,2] [] [] t174661 = true := by
  decide +kernel
def t174660 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t174660_ok : checkTreeNode 11 72 12 [3,1,6,0,0,5,9,8,0,2] [11] [] t174660 = true := by
  decide +kernel
def t174659 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t174659_ok : checkTreeNode 11 72 12 [3,1,6,0,9,5,0,8,11,2] [] [] t174659 = true := by
  decide +kernel
def t174658 : CertTree := (.branch false t201214 [(3,t201215),(8,t201216)])
theorem t174658_ok : checkTreeNode 11 72 12 [3,1,6,0,9,5,11,8,0,2] [] [] t174658 = true := by
  dsimp only [t174658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201214_ok,t201215_ok,t201216_ok]
  decide +kernel
def t174657 : CertTree := (.branch false t201211 [(6,t201212),(8,t201213)])
theorem t174657_ok : checkTreeNode 11 72 12 [3,1,6,11,9,5,0,8,0,2] [] [] t174657 = true := by
  dsimp only [t174657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201211_ok,t201212_ok,t201213_ok]
  decide +kernel
def t174656 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t174656_ok : checkTreeNode 11 72 12 [3,1,6,0,9,5,0,8,0,2] [11] [] t174656 = true := by
  decide +kernel
def t174655 : CertTree := (.conflictDup 0 4 7 9)
theorem t174655_ok : checkTreeNode 11 72 12 [3,1,6,9,0,5,0,8,11,2] [] [] t174655 = true := by
  decide +kernel
def t174654 : CertTree := (.conflictDup 0 4 6 8)
theorem t174654_ok : checkTreeNode 11 72 12 [3,1,6,9,0,5,11,8,0,2] [] [] t174654 = true := by
  decide +kernel
def t174653 : CertTree := (.conflictDup 1 4 4 6)
theorem t174653_ok : checkTreeNode 11 72 12 [3,1,6,9,11,5,0,8,0,2] [] [] t174653 = true := by
  decide +kernel
def t174652 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t174652_ok : checkTreeNode 11 72 12 [3,1,6,9,0,5,0,8,0,2] [11] [] t174652 = true := by
  decide +kernel
def t174651 : CertTree := (.conflictDup 5 7 8 10)
theorem t174651_ok : checkTreeNode 11 72 12 [3,1,6,0,0,5,8,9,11,2] [] [] t174651 = true := by
  decide +kernel
def t174650 : CertTree := (.branch false t201208 [(3,t201209),(8,t201210)])
theorem t174650_ok : checkTreeNode 11 72 12 [3,1,6,0,11,5,8,9,0,2] [] [] t174650 = true := by
  dsimp only [t174650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201208_ok,t201209_ok,t201210_ok]
  decide +kernel
def t174649 : CertTree := (.conflictDup 2 4 6 8)
theorem t174649_ok : checkTreeNode 11 72 12 [3,1,6,11,0,5,8,9,0,2] [] [] t174649 = true := by
  decide +kernel
def t174648 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t174648_ok : checkTreeNode 11 72 12 [3,1,6,0,0,5,8,9,0,2] [11] [] t174648 = true := by
  decide +kernel
def t174647 : CertTree := (.conflictDup 4 6 8 10)
theorem t174647_ok : checkTreeNode 11 72 12 [3,1,6,0,8,5,0,9,11,2] [] [] t174647 = true := by
  decide +kernel
def t174646 : CertTree := (.branch false t201205 [(3,t201206),(8,t201207)])
theorem t174646_ok : checkTreeNode 11 72 12 [3,1,6,0,8,5,11,9,0,2] [] [] t174646 = true := by
  dsimp only [t174646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201205_ok,t201206_ok,t201207_ok]
  decide +kernel
def t174645 : CertTree := (.branch false t201202 [(6,t201203),(8,t201204)])
theorem t174645_ok : checkTreeNode 11 72 12 [3,1,6,11,8,5,0,9,0,2] [] [] t174645 = true := by
  dsimp only [t174645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201202_ok,t201203_ok,t201204_ok]
  decide +kernel
def t174644 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t174644_ok : checkTreeNode 11 72 12 [3,1,6,0,8,5,0,9,0,2] [11] [] t174644 = true := by
  decide +kernel
def t174643 : CertTree := (.conflictDup 3 6 6 10)
theorem t174643_ok : checkTreeNode 11 72 12 [3,1,0,11,5,9,10,7,6,2] [] [] t174643 = true := by
  decide +kernel
def t174642 : CertTree := (.conflictDup 0 3 7 10)
theorem t174642_ok : checkTreeNode 11 72 12 [3,1,11,0,5,9,10,7,6,2] [] [] t174642 = true := by
  decide +kernel
def t174641 : CertTree := (.dual 2 [(1,p 0x48e18c4),(1,p 0x2108)] [])
theorem t174641_ok : checkTreeNode 11 72 12 [3,1,0,0,5,9,10,7,6,2] [11] [] t174641 = true := by
  decide +kernel
def t174640 : CertTree := (.conflictDup 3 6 6 10)
theorem t174640_ok : checkTreeNode 11 72 12 [3,1,0,9,5,11,10,7,6,2] [] [] t174640 = true := by
  decide +kernel
def t174639 : CertTree := (.conflictDup 0 3 7 10)
theorem t174639_ok : checkTreeNode 11 72 12 [3,1,11,9,5,0,10,7,6,2] [] [] t174639 = true := by
  decide +kernel
def t174638 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t174638_ok : checkTreeNode 11 72 12 [3,1,0,9,5,0,10,7,6,2] [11] [] t174638 = true := by
  decide +kernel
def t174637 : CertTree := (.branch false t201199 [(3,t201200),(5,t201201)])
theorem t174637_ok : checkTreeNode 11 72 12 [3,1,10,0,5,0,7,9,6,2] [] [] t174637 = true := by
  dsimp only [t174637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201199_ok,t201200_ok,t201201_ok]
  decide +kernel
def t174636 : CertTree := (.conflictDup 3 6 6 9)
theorem t174636_ok : checkTreeNode 11 72 12 [3,1,0,10,5,9,7,11,6,2] [] [] t174636 = true := by
  decide +kernel
def t174635 : CertTree := (.conflictDup 2 4 4 7)
theorem t174635_ok : checkTreeNode 11 72 12 [3,1,11,10,5,9,7,0,6,2] [] [] t174635 = true := by
  decide +kernel
def t174634 : CertTree := (.branch false t201196 [(2,t201197),(7,t201198)])
theorem t174634_ok : checkTreeNode 11 72 12 [3,1,0,10,5,9,7,0,6,2] [11] [] t174634 = true := by
  dsimp only [t174634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201196_ok,t201197_ok,t201198_ok]
  decide +kernel
def t174633 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t174633_ok : checkTreeNode 11 72 12 [3,1,0,0,5,9,7,11,6,2] [10] [] t174633 = true := by
  decide +kernel
def t174632 : CertTree := (.conflictDup 3 5 5 7)
theorem t174632_ok : checkTreeNode 11 72 12 [3,1,0,11,5,9,7,0,6,2] [10] [] t174632 = true := by
  decide +kernel
def t174631 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t174631_ok : checkTreeNode 11 72 12 [3,1,11,0,5,9,7,0,6,2] [10] [] t174631 = true := by
  decide +kernel
def t174630 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174630_ok : checkTreeNode 11 72 12 [3,1,0,0,5,9,7,0,6,2] [11,10] [] t174630 = true := by
  decide +kernel
def t174629 : CertTree := (.conflictDup 5 7 7 10)
theorem t174629_ok : checkTreeNode 11 72 12 [3,1,0,9,5,11,7,10,6,2] [] [] t174629 = true := by
  decide +kernel
def t174628 : CertTree := (.conflictDup 2 5 6 10)
theorem t174628_ok : checkTreeNode 11 72 12 [3,1,11,9,5,0,7,10,6,2] [] [] t174628 = true := by
  decide +kernel
def t174627 : CertTree := (.branch false t201193 [(2,t201194),(5,t201195)])
theorem t174627_ok : checkTreeNode 11 72 12 [3,1,0,9,5,0,7,10,6,2] [11] [] t174627 = true := by
  dsimp only [t174627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201193_ok,t201194_ok,t201195_ok]
  decide +kernel
def t174626 : CertTree := (.conflictDup 5 7 7 9)
theorem t174626_ok : checkTreeNode 11 72 12 [3,1,0,9,5,10,7,11,6,2] [] [] t174626 = true := by
  decide +kernel
def t174625 : CertTree := (.conflictDup 0 3 4 6)
theorem t174625_ok : checkTreeNode 11 72 12 [3,1,11,9,5,10,7,0,6,2] [] [] t174625 = true := by
  decide +kernel
def t174624 : CertTree := (.branch false t201190 [(2,t201191),(7,t201192)])
theorem t174624_ok : checkTreeNode 11 72 12 [3,1,0,9,5,10,7,0,6,2] [11] [] t174624 = true := by
  dsimp only [t174624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201190_ok,t201191_ok,t201192_ok]
  decide +kernel
def t174623 : CertTree := (.branch false t201187 [(2,t201188),(5,t201189)])
theorem t174623_ok : checkTreeNode 11 72 12 [3,1,0,9,5,0,7,11,6,2] [10] [] t174623 = true := by
  dsimp only [t174623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201187_ok,t201188_ok,t201189_ok]
  decide +kernel
def t174622 : CertTree := (.branch false t201184 [(2,t201185),(7,t201186)])
theorem t174622_ok : checkTreeNode 11 72 12 [3,1,0,9,5,11,7,0,6,2] [10] [] t174622 = true := by
  dsimp only [t174622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201184_ok,t201185_ok,t201186_ok]
  decide +kernel
def t174621 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t174621_ok : checkTreeNode 11 72 12 [3,1,11,9,5,0,7,0,6,2] [10] [] t174621 = true := by
  decide +kernel
def t174620 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174620_ok : checkTreeNode 11 72 12 [3,1,0,9,5,0,7,0,6,2] [11,10] [] t174620 = true := by
  decide +kernel
def t174619 : CertTree := (.branch false t201181 [(3,t201182),(5,t201183)])
theorem t174619_ok : checkTreeNode 11 72 12 [3,1,9,0,5,0,7,11,6,2] [] [] t174619 = true := by
  dsimp only [t174619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201181_ok,t201182_ok,t201183_ok]
  decide +kernel
def t174618 : CertTree := (.branch false t201178 [(3,t201179),(7,t201180)])
theorem t174618_ok : checkTreeNode 11 72 12 [3,1,9,0,5,11,7,0,6,2] [] [] t174618 = true := by
  dsimp only [t174618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201178_ok,t201179_ok,t201180_ok]
  decide +kernel
def t174617 : CertTree := (.branch false t201175 [(5,t201176),(7,t201177)])
theorem t174617_ok : checkTreeNode 11 72 12 [3,1,9,11,5,0,7,0,6,2] [] [] t174617 = true := by
  dsimp only [t174617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201175_ok,t201176_ok,t201177_ok]
  decide +kernel
def t174616 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t174616_ok : checkTreeNode 11 72 12 [3,1,9,0,5,0,7,0,6,2] [11] [] t174616 = true := by
  decide +kernel
def t174615 : CertTree := (.conflictDup 5 7 7 9)
theorem t174615_ok : checkTreeNode 11 72 12 [3,1,0,0,5,10,7,11,6,2] [9] [] t174615 = true := by
  decide +kernel
def t174614 : CertTree := (.branch false t201172 [(2,t201173),(7,t201174)])
theorem t174614_ok : checkTreeNode 11 72 12 [3,1,0,11,5,10,7,0,6,2] [9] [] t174614 = true := by
  dsimp only [t174614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201172_ok,t201173_ok,t201174_ok]
  decide +kernel
def t174613 : CertTree := (.conflictDup 0 3 4 6)
theorem t174613_ok : checkTreeNode 11 72 12 [3,1,11,0,5,10,7,0,6,2] [9] [] t174613 = true := by
  decide +kernel
def t174612 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174612_ok : checkTreeNode 11 72 12 [3,1,0,0,5,10,7,0,6,2] [11,9] [] t174612 = true := by
  decide +kernel
def t174611 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t174611_ok : checkTreeNode 11 72 12 [3,1,0,10,5,0,7,11,6,2] [9] [] t174611 = true := by
  decide +kernel
def t174610 : CertTree := (.branch false t201169 [(2,t201170),(7,t201171)])
theorem t174610_ok : checkTreeNode 11 72 12 [3,1,0,10,5,11,7,0,6,2] [9] [] t174610 = true := by
  dsimp only [t174610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201169_ok,t201170_ok,t201171_ok]
  decide +kernel
def t174609 : CertTree := (.conflictDup 0 3 3 5)
theorem t174609_ok : checkTreeNode 11 72 12 [3,1,11,10,5,0,7,0,6,2] [9] [] t174609 = true := by
  decide +kernel
def t174608 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174608_ok : checkTreeNode 11 72 12 [3,1,0,10,5,0,7,0,6,2] [11,9] [] t174608 = true := by
  decide +kernel
def t174607 : CertTree := (.advance 4 6 t201168)
theorem t174607_ok : checkTreeNode 11 72 12 [3,1,0,10,5,7,9,11,6,2] [] [] t174607 = true := by
  dsimp only [t174607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201168_ok]
  decide +kernel
def t174606 : CertTree := (.conflictDup 2 4 4 7)
theorem t174606_ok : checkTreeNode 11 72 12 [3,1,11,10,5,7,9,0,6,2] [] [] t174606 = true := by
  decide +kernel
def t174605 : CertTree := (.advance 4 6 t201167)
theorem t174605_ok : checkTreeNode 11 72 12 [3,1,0,10,5,7,9,0,6,2] [11] [] t174605 = true := by
  dsimp only [t174605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201167_ok]
  decide +kernel
def t174604 : CertTree := (.advance 4 6 t201166)
theorem t174604_ok : checkTreeNode 11 72 12 [3,1,10,0,5,7,9,0,6,2] [] [] t174604 = true := by
  dsimp only [t174604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201166_ok]
  decide +kernel
def t174603 : CertTree := (.conflictDup 5 7 7 10)
theorem t174603_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,11,10,6,2] [] [] t174603 = true := by
  decide +kernel
def t174602 : CertTree := (.conflictDup 1 3 4 6)
theorem t174602_ok : checkTreeNode 11 72 12 [3,1,11,9,5,7,0,10,6,2] [] [] t174602 = true := by
  decide +kernel
def t174601 : CertTree := (.dual 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] [])
theorem t174601_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,0,10,6,2] [11] [] t174601 = true := by
  decide +kernel
def t174600 : CertTree := (.conflictDup 5 7 7 9)
theorem t174600_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,10,11,6,2] [] [] t174600 = true := by
  decide +kernel
def t174599 : CertTree := (.conflictDup 1 3 4 6)
theorem t174599_ok : checkTreeNode 11 72 12 [3,1,11,9,5,7,10,0,6,2] [] [] t174599 = true := by
  decide +kernel
def t174598 : CertTree := (.advance 4 6 t201165)
theorem t174598_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,10,0,6,2] [11] [] t174598 = true := by
  dsimp only [t174598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201165_ok]
  decide +kernel
def t174597 : CertTree := (.advance 3 5 t201164)
theorem t174597_ok : checkTreeNode 11 72 12 [3,1,0,7,5,11,10,9,6,2] [] [] t174597 = true := by
  dsimp only [t174597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201164_ok]
  decide +kernel
def t174596 : CertTree := (.conflictDup 0 3 7 9)
theorem t174596_ok : checkTreeNode 11 72 12 [3,1,11,7,5,0,10,9,6,2] [] [] t174596 = true := by
  decide +kernel
def t174595 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t174595_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,10,9,6,2] [11] [] t174595 = true := by
  decide +kernel
def t174594 : CertTree := (.conflictDup 4 6 7 9)
theorem t174594_ok : checkTreeNode 11 72 12 [3,1,0,7,5,11,9,10,6,2] [] [] t174594 = true := by
  decide +kernel
def t174593 : CertTree := (.conflictDup 2 4 7 10)
theorem t174593_ok : checkTreeNode 11 72 12 [3,1,11,7,5,0,9,10,6,2] [] [] t174593 = true := by
  decide +kernel
def t174592 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t174592_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,9,10,6,2] [11] [] t174592 = true := by
  decide +kernel
def t174591 : CertTree := (.conflictDup 5 7 7 10)
theorem t174591_ok : checkTreeNode 11 72 12 [3,1,0,7,5,10,9,11,6,2] [] [] t174591 = true := by
  decide +kernel
def t174590 : CertTree := (.conflictDup 1 4 5 7)
theorem t174590_ok : checkTreeNode 11 72 12 [3,1,11,7,5,10,9,0,6,2] [] [] t174590 = true := by
  decide +kernel
def t174589 : CertTree := (.advance 3 5 t201163)
theorem t174589_ok : checkTreeNode 11 72 12 [3,1,0,7,5,10,9,0,6,2] [11] [] t174589 = true := by
  dsimp only [t174589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201163_ok]
  decide +kernel
def t174588 : CertTree := (.advance 3 5 t201162)
theorem t174588_ok : checkTreeNode 11 72 12 [3,1,10,7,5,0,9,0,6,2] [] [] t174588 = true := by
  dsimp only [t174588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201162_ok]
  decide +kernel
def t174587 : CertTree := (.conflictDup 3 6 6 8)
theorem t174587_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,11,10,6,2] [] [] t174587 = true := by
  decide +kernel
def t174586 : CertTree := (.conflictDup 2 4 7 10)
theorem t174586_ok : checkTreeNode 11 72 12 [3,1,11,7,5,9,0,10,6,2] [] [] t174586 = true := by
  decide +kernel
def t174585 : CertTree := (.dual 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] [])
theorem t174585_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,0,10,6,2] [11] [] t174585 = true := by
  decide +kernel
def t174584 : CertTree := (.conflictDup 5 7 7 10)
theorem t174584_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,10,11,6,2] [] [] t174584 = true := by
  decide +kernel
def t174583 : CertTree := (.conflictDup 1 4 5 7)
theorem t174583_ok : checkTreeNode 11 72 12 [3,1,11,7,5,9,10,0,6,2] [] [] t174583 = true := by
  decide +kernel
def t174582 : CertTree := (.advance 3 5 t201161)
theorem t174582_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,10,0,6,2] [11] [] t174582 = true := by
  dsimp only [t174582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201161_ok]
  decide +kernel
def t139951 : CertTree := (.branch false t174660 [(3,t174661),(4,t174662),(8,t174663)])
theorem t139951_ok : checkTreeNode 11 72 11 [3,1,6,0,0,5,9,8,0,2] [] [] t139951 = true := by
  dsimp only [t139951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174660_ok,t174661_ok,t174662_ok,t174663_ok]
  decide +kernel
def t139950 : CertTree := (.branch false t174656 [(3,t174657),(6,t174658),(8,t174659)])
theorem t139950_ok : checkTreeNode 11 72 11 [3,1,6,0,9,5,0,8,0,2] [] [] t139950 = true := by
  dsimp only [t139950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174656_ok,t174657_ok,t174658_ok,t174659_ok]
  decide +kernel
def t139949 : CertTree := (.branch false t174652 [(4,t174653),(6,t174654),(8,t174655)])
theorem t139949_ok : checkTreeNode 11 72 11 [3,1,6,9,0,5,0,8,0,2] [] [] t139949 = true := by
  dsimp only [t139949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174652_ok,t174653_ok,t174654_ok,t174655_ok]
  decide +kernel
def t139948 : CertTree := (.branch false t174648 [(3,t174649),(4,t174650),(8,t174651)])
theorem t139948_ok : checkTreeNode 11 72 11 [3,1,6,0,0,5,8,9,0,2] [] [] t139948 = true := by
  dsimp only [t139948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174648_ok,t174649_ok,t174650_ok,t174651_ok]
  decide +kernel
def t139947 : CertTree := (.branch false t174644 [(3,t174645),(6,t174646),(8,t174647)])
theorem t139947_ok : checkTreeNode 11 72 11 [3,1,6,0,8,5,0,9,0,2] [] [] t139947 = true := by
  dsimp only [t139947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174644_ok,t174645_ok,t174646_ok,t174647_ok]
  decide +kernel
def t139946 : CertTree := (.conflictDup 4 6 7 10)
theorem t139946_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,9,7,6,2] [] [] t139946 = true := by
  decide +kernel
def t139945 : CertTree := (.conflictDup 3 5 7 10)
theorem t139945_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,9,7,6,2] [] [] t139945 = true := by
  decide +kernel
def t139944 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t139944_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,9,7,6,2] [] [] t139944 = true := by
  decide +kernel
def t139943 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t139943_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,9,7,6,2] [10] [] t139943 = true := by
  decide +kernel
def t139942 : CertTree := (.branch false t174641 [(2,t174642),(3,t174643)])
theorem t139942_ok : checkTreeNode 11 72 11 [3,1,0,0,5,9,10,7,6,2] [] [] t139942 = true := by
  dsimp only [t139942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174641_ok,t174642_ok,t174643_ok]
  decide +kernel
def t139941 : CertTree := (.conflictDup 3 5 7 10)
theorem t139941_ok : checkTreeNode 11 72 11 [3,1,0,10,5,9,0,7,6,2] [] [] t139941 = true := by
  decide +kernel
def t139940 : CertTree := (.conflictDup 0 3 4 6)
theorem t139940_ok : checkTreeNode 11 72 11 [3,1,10,0,5,9,0,7,6,2] [] [] t139940 = true := by
  decide +kernel
def t139939 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t139939_ok : checkTreeNode 11 72 11 [3,1,0,0,5,9,0,7,6,2] [10] [] t139939 = true := by
  decide +kernel
def t139938 : CertTree := (.branch false t174638 [(2,t174639),(5,t174640)])
theorem t139938_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,10,7,6,2] [] [] t139938 = true := by
  dsimp only [t139938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174638_ok,t174639_ok,t174640_ok]
  decide +kernel
def t139937 : CertTree := (.conflictDup 4 6 7 10)
theorem t139937_ok : checkTreeNode 11 72 11 [3,1,0,9,5,10,0,7,6,2] [] [] t139937 = true := by
  decide +kernel
def t139936 : CertTree := (.conflictDup 0 3 3 5)
theorem t139936_ok : checkTreeNode 11 72 11 [3,1,10,9,5,0,0,7,6,2] [] [] t139936 = true := by
  decide +kernel
def t139935 : CertTree := (.dual 10000 [(3333,p 0x79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t139935_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,0,7,6,2] [10] [] t139935 = true := by
  decide +kernel
def t139934 : CertTree := (.conflictDup 5 7 7 10)
theorem t139934_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,7,9,6,2] [] [] t139934 = true := by
  decide +kernel
def t139933 : CertTree := (.conflictDup 3 5 7 9)
theorem t139933_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,7,9,6,2] [] [] t139933 = true := by
  decide +kernel
def t139932 : CertTree := (.advance 1 3 t174637)
theorem t139932_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,7,9,6,2] [] [] t139932 = true := by
  dsimp only [t139932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174637_ok]
  decide +kernel
def t139931 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t139931_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,7,9,6,2] [10] [] t139931 = true := by
  decide +kernel
def t139930 : CertTree := (.conflictDup 5 7 7 9)
theorem t139930_ok : checkTreeNode 11 72 11 [3,1,0,0,5,9,7,10,6,2] [] [] t139930 = true := by
  decide +kernel
def t139929 : CertTree := (.branch false t174634 [(2,t174635),(7,t174636)])
theorem t139929_ok : checkTreeNode 11 72 11 [3,1,0,10,5,9,7,0,6,2] [] [] t139929 = true := by
  dsimp only [t139929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174634_ok,t174635_ok,t174636_ok]
  decide +kernel
def t139928 : CertTree := (.conflictDup 0 3 4 6)
theorem t139928_ok : checkTreeNode 11 72 11 [3,1,10,0,5,9,7,0,6,2] [] [] t139928 = true := by
  decide +kernel
def t139927 : CertTree := (.branch false t174630 [(2,t174631),(3,t174632),(7,t174633)])
theorem t139927_ok : checkTreeNode 11 72 11 [3,1,0,0,5,9,7,0,6,2] [10] [] t139927 = true := by
  dsimp only [t139927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174630_ok,t174631_ok,t174632_ok,t174633_ok]
  decide +kernel
def t139926 : CertTree := (.branch false t174627 [(2,t174628),(5,t174629)])
theorem t139926_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,7,10,6,2] [] [] t139926 = true := by
  dsimp only [t139926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174627_ok,t174628_ok,t174629_ok]
  decide +kernel
def t139925 : CertTree := (.branch false t174624 [(2,t174625),(7,t174626)])
theorem t139925_ok : checkTreeNode 11 72 11 [3,1,0,9,5,10,7,0,6,2] [] [] t139925 = true := by
  dsimp only [t139925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174624_ok,t174625_ok,t174626_ok]
  decide +kernel
def t139924 : CertTree := (.conflictDup 0 3 3 5)
theorem t139924_ok : checkTreeNode 11 72 11 [3,1,10,9,5,0,7,0,6,2] [] [] t139924 = true := by
  decide +kernel
def t139923 : CertTree := (.branch false t174620 [(2,t174621),(5,t174622),(7,t174623)])
theorem t139923_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,7,0,6,2] [10] [] t139923 = true := by
  dsimp only [t139923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174620_ok,t174621_ok,t174622_ok,t174623_ok]
  decide +kernel
def t139922 : CertTree := (.branch false t174616 [(3,t174617),(5,t174618),(7,t174619)])
theorem t139922_ok : checkTreeNode 11 72 11 [3,1,9,0,5,0,7,0,6,2] [] [] t139922 = true := by
  dsimp only [t139922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174616_ok,t174617_ok,t174618_ok,t174619_ok]
  decide +kernel
def t139921 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t139921_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,7,10,6,2] [9] [] t139921 = true := by
  decide +kernel
def t139920 : CertTree := (.branch false t174612 [(2,t174613),(3,t174614),(7,t174615)])
theorem t139920_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,7,0,6,2] [9] [] t139920 = true := by
  dsimp only [t139920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174612_ok,t174613_ok,t174614_ok,t174615_ok]
  decide +kernel
def t139919 : CertTree := (.branch false t174608 [(2,t174609),(5,t174610),(7,t174611)])
theorem t139919_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,7,0,6,2] [9] [] t139919 = true := by
  dsimp only [t139919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174608_ok,t174609_ok,t174610_ok,t174611_ok]
  decide +kernel
def t139918 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t139918_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,7,0,6,2] [9] [] t139918 = true := by
  decide +kernel
def t139917 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139917_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,7,0,6,2] [10,9] [] t139917 = true := by
  decide +kernel
def t139916 : CertTree := (.conflictDup 5 7 7 10)
theorem t139916_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,10,9,6,2] [] [] t139916 = true := by
  decide +kernel
def t139915 : CertTree := (.conflictDup 3 5 7 9)
theorem t139915_ok : checkTreeNode 11 72 11 [3,1,0,10,5,7,0,9,6,2] [] [] t139915 = true := by
  decide +kernel
def t139914 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t139914_ok : checkTreeNode 11 72 11 [3,1,10,0,5,7,0,9,6,2] [] [] t139914 = true := by
  decide +kernel
def t139913 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t139913_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,0,9,6,2] [10] [] t139913 = true := by
  decide +kernel
def t139912 : CertTree := (.conflictDup 5 7 7 9)
theorem t139912_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,9,10,6,2] [] [] t139912 = true := by
  decide +kernel
def t139911 : CertTree := (.branch false t174605 [(2,t174606),(7,t174607)])
theorem t139911_ok : checkTreeNode 11 72 11 [3,1,0,10,5,7,9,0,6,2] [] [] t139911 = true := by
  dsimp only [t139911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174605_ok,t174606_ok,t174607_ok]
  decide +kernel
def t139910 : CertTree := (.advance 1 3 t174604)
theorem t139910_ok : checkTreeNode 11 72 11 [3,1,10,0,5,7,9,0,6,2] [] [] t139910 = true := by
  dsimp only [t139910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174604_ok]
  decide +kernel
def t139909 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t139909_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,9,0,6,2] [10] [] t139909 = true := by
  decide +kernel
def t139908 : CertTree := (.branch false t174601 [(2,t174602),(6,t174603)])
theorem t139908_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,0,10,6,2] [] [] t139908 = true := by
  dsimp only [t139908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174601_ok,t174602_ok,t174603_ok]
  decide +kernel
def t139907 : CertTree := (.branch false t174598 [(2,t174599),(7,t174600)])
theorem t139907_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,10,0,6,2] [] [] t139907 = true := by
  dsimp only [t139907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174598_ok,t174599_ok,t174600_ok]
  decide +kernel
def t139906 : CertTree := (.conflictDup 0 3 3 5)
theorem t139906_ok : checkTreeNode 11 72 11 [3,1,10,9,5,7,0,0,6,2] [] [] t139906 = true := by
  decide +kernel
def t139905 : CertTree := (.dual 2 [(1,p 0x111ce70e18c4),(1,p 0x2239ce)] [])
theorem t139905_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,0,0,6,2] [10] [] t139905 = true := by
  decide +kernel
def t139904 : CertTree := (.branch false t174595 [(2,t174596),(5,t174597)])
theorem t139904_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,10,9,6,2] [] [] t139904 = true := by
  dsimp only [t139904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174595_ok,t174596_ok,t174597_ok]
  decide +kernel
def t139903 : CertTree := (.conflictDup 4 6 7 9)
theorem t139903_ok : checkTreeNode 11 72 11 [3,1,0,7,5,10,0,9,6,2] [] [] t139903 = true := by
  decide +kernel
def t139902 : CertTree := (.conflictDup 2 4 7 10)
theorem t139902_ok : checkTreeNode 11 72 11 [3,1,10,7,5,0,0,9,6,2] [] [] t139902 = true := by
  decide +kernel
def t139901 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t139901_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,0,9,6,2] [10] [] t139901 = true := by
  decide +kernel
def t139900 : CertTree := (.branch false t174592 [(2,t174593),(5,t174594)])
theorem t139900_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,9,10,6,2] [] [] t139900 = true := by
  dsimp only [t139900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174592_ok,t174593_ok,t174594_ok]
  decide +kernel
def t139899 : CertTree := (.branch false t174589 [(2,t174590),(7,t174591)])
theorem t139899_ok : checkTreeNode 11 72 11 [3,1,0,7,5,10,9,0,6,2] [] [] t139899 = true := by
  dsimp only [t139899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174589_ok,t174590_ok,t174591_ok]
  decide +kernel
def t139898 : CertTree := (.advance 1 3 t174588)
theorem t139898_ok : checkTreeNode 11 72 11 [3,1,10,7,5,0,9,0,6,2] [] [] t139898 = true := by
  dsimp only [t139898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174588_ok]
  decide +kernel
def t139897 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t139897_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,9,0,6,2] [10] [] t139897 = true := by
  decide +kernel
def t139896 : CertTree := (.branch false t174585 [(2,t174586),(6,t174587)])
theorem t139896_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,0,10,6,2] [] [] t139896 = true := by
  dsimp only [t139896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174585_ok,t174586_ok,t174587_ok]
  decide +kernel
def t139895 : CertTree := (.branch false t174582 [(2,t174583),(7,t174584)])
theorem t139895_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,10,0,6,2] [] [] t139895 = true := by
  dsimp only [t139895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174582_ok,t174583_ok,t174584_ok]
  decide +kernel
def t139894 : CertTree := (.conflictDup 0 3 4 6)
theorem t139894_ok : checkTreeNode 11 72 11 [3,1,10,7,5,9,0,0,6,2] [] [] t139894 = true := by
  decide +kernel
def t139893 : CertTree := (.dual 8 [(1,p 0x1544739839ca2c518820c2),(4,p 0x2239ce)] [])
theorem t139893_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,0,0,6,2] [10] [] t139893 = true := by
  decide +kernel
def t100800 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t100800_ok : checkTreeNode 11 72 10 [3,1,6,0,0,5,0,8,9,2] [] [] t100800 = true := by
  decide +kernel
def t100799 : CertTree := (.advance 0 3 t139951)
theorem t100799_ok : checkTreeNode 11 72 10 [3,1,6,0,0,5,9,8,0,2] [] [] t100799 = true := by
  dsimp only [t100799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139951_ok]
  decide +kernel
def t100798 : CertTree := (.advance 0 3 t139950)
theorem t100798_ok : checkTreeNode 11 72 10 [3,1,6,0,9,5,0,8,0,2] [] [] t100798 = true := by
  dsimp only [t100798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139950_ok]
  decide +kernel
def t100797 : CertTree := (.advance 0 3 t139949)
theorem t100797_ok : checkTreeNode 11 72 10 [3,1,6,9,0,5,0,8,0,2] [] [] t100797 = true := by
  dsimp only [t100797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139949_ok]
  decide +kernel
def t100796 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t100796_ok : checkTreeNode 11 72 10 [3,1,6,0,0,5,0,8,0,2] [9] [] t100796 = true := by
  decide +kernel
def t100795 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t100795_ok : checkTreeNode 11 72 10 [3,1,6,0,0,5,8,0,9,2] [] [] t100795 = true := by
  decide +kernel
def t100794 : CertTree := (.advance 0 3 t139948)
theorem t100794_ok : checkTreeNode 11 72 10 [3,1,6,0,0,5,8,9,0,2] [] [] t100794 = true := by
  dsimp only [t100794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139948_ok]
  decide +kernel
def t100793 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t100793_ok : checkTreeNode 11 72 10 [3,1,6,0,9,5,8,0,0,2] [] [] t100793 = true := by
  decide +kernel
def t100792 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x548420294a)] [])
theorem t100792_ok : checkTreeNode 11 72 10 [3,1,6,9,0,5,8,0,0,2] [] [] t100792 = true := by
  decide +kernel
def t100791 : CertTree := (.dual 16 [(1,p 0xaaa4a0e25061e68c41862082102),(1,p 0x555210710830f24420c2104),(1,p 0xa94840d24420c2104),(1,p 0x548420314a)] [])
theorem t100791_ok : checkTreeNode 11 72 10 [3,1,6,0,0,5,8,0,0,2] [9] [] t100791 = true := by
  decide +kernel
def t100790 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t100790_ok : checkTreeNode 11 72 10 [3,1,6,0,8,5,0,0,9,2] [] [] t100790 = true := by
  decide +kernel
def t100789 : CertTree := (.advance 0 3 t139947)
theorem t100789_ok : checkTreeNode 11 72 10 [3,1,6,0,8,5,0,9,0,2] [] [] t100789 = true := by
  dsimp only [t100789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139947_ok]
  decide +kernel
def t100788 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t100788_ok : checkTreeNode 11 72 10 [3,1,6,0,8,5,9,0,0,2] [] [] t100788 = true := by
  decide +kernel
def t100787 : CertTree := (.dual 10000 [(667,p 0x55554839841ca),(666,p 0x5554c739839ca),(1334,p 0xaa239ce)] [])
theorem t100787_ok : checkTreeNode 11 72 10 [3,1,6,9,8,5,0,0,0,2] [] [] t100787 = true := by
  decide +kernel
def t100786 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t100786_ok : checkTreeNode 11 72 10 [3,1,6,0,8,5,0,0,0,2] [9] [] t100786 = true := by
  decide +kernel
def t100785 : CertTree := (.branch false t139943 [(2,t139944),(3,t139945),(5,t139946)])
theorem t100785_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,9,7,6,2] [] [] t100785 = true := by
  dsimp only [t100785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139943_ok,t139944_ok,t139945_ok,t139946_ok]
  decide +kernel
def t100784 : CertTree := (.branch false t139939 [(2,t139940),(3,t139941),(6,t139942)])
theorem t100784_ok : checkTreeNode 11 72 10 [3,1,0,0,5,9,0,7,6,2] [] [] t100784 = true := by
  dsimp only [t100784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139939_ok,t139940_ok,t139941_ok,t139942_ok]
  decide +kernel
def t100783 : CertTree := (.branch false t139935 [(2,t139936),(5,t139937),(6,t139938)])
theorem t100783_ok : checkTreeNode 11 72 10 [3,1,0,9,5,0,0,7,6,2] [] [] t100783 = true := by
  dsimp only [t100783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139935_ok,t139936_ok,t139937_ok,t139938_ok]
  decide +kernel
def t100782 : CertTree := (.conflictDup 0 3 7 9)
theorem t100782_ok : checkTreeNode 11 72 10 [3,1,9,0,5,0,0,7,6,2] [] [] t100782 = true := by
  decide +kernel
def t100781 : CertTree := (.dual 3 [(1,p 0x1e78c628b1c318818c2)] [])
theorem t100781_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,0,7,6,2] [9] [] t100781 = true := by
  decide +kernel
def t100780 : CertTree := (.branch false t139931 [(2,t139932),(3,t139933),(5,t139934)])
theorem t100780_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,7,9,6,2] [] [] t100780 = true := by
  dsimp only [t100780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139931_ok,t139932_ok,t139933_ok,t139934_ok]
  decide +kernel
def t100779 : CertTree := (.branch false t139927 [(2,t139928),(3,t139929),(7,t139930)])
theorem t100779_ok : checkTreeNode 11 72 10 [3,1,0,0,5,9,7,0,6,2] [] [] t100779 = true := by
  dsimp only [t100779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139927_ok,t139928_ok,t139929_ok,t139930_ok]
  decide +kernel
def t100778 : CertTree := (.branch false t139923 [(2,t139924),(5,t139925),(7,t139926)])
theorem t100778_ok : checkTreeNode 11 72 10 [3,1,0,9,5,0,7,0,6,2] [] [] t100778 = true := by
  dsimp only [t100778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139923_ok,t139924_ok,t139925_ok,t139926_ok]
  decide +kernel
def t100777 : CertTree := (.advance 1 3 t139922)
theorem t100777_ok : checkTreeNode 11 72 10 [3,1,9,0,5,0,7,0,6,2] [] [] t100777 = true := by
  dsimp only [t100777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139922_ok]
  decide +kernel
def t100776 : CertTree := (.branch false t139917 [(2,t139918),(3,t139919),(5,t139920),(7,t139921)])
theorem t100776_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,7,0,6,2] [9] [] t100776 = true := by
  dsimp only [t100776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139917_ok,t139918_ok,t139919_ok,t139920_ok,t139921_ok]
  decide +kernel
def t100775 : CertTree := (.branch false t139913 [(2,t139914),(3,t139915),(6,t139916)])
theorem t100775_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,9,6,2] [] [] t100775 = true := by
  dsimp only [t100775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139913_ok,t139914_ok,t139915_ok,t139916_ok]
  decide +kernel
def t100774 : CertTree := (.branch false t139909 [(2,t139910),(3,t139911),(7,t139912)])
theorem t100774_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,9,0,6,2] [] [] t100774 = true := by
  dsimp only [t100774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139909_ok,t139910_ok,t139911_ok,t139912_ok]
  decide +kernel
def t100773 : CertTree := (.branch false t139905 [(2,t139906),(6,t139907),(7,t139908)])
theorem t100773_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,0,0,6,2] [] [] t100773 = true := by
  dsimp only [t100773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139905_ok,t139906_ok,t139907_ok,t139908_ok]
  decide +kernel
def t100772 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t100772_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,0,0,6,2] [] [] t100772 = true := by
  decide +kernel
def t100771 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t100771_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,0,6,2] [9] [] t100771 = true := by
  decide +kernel
def t100770 : CertTree := (.branch false t139901 [(2,t139902),(5,t139903),(6,t139904)])
theorem t100770_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,0,9,6,2] [] [] t100770 = true := by
  dsimp only [t100770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139901_ok,t139902_ok,t139903_ok,t139904_ok]
  decide +kernel
def t100769 : CertTree := (.branch false t139897 [(2,t139898),(5,t139899),(7,t139900)])
theorem t100769_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,9,0,6,2] [] [] t100769 = true := by
  dsimp only [t100769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139897_ok,t139898_ok,t139899_ok,t139900_ok]
  decide +kernel
def t100768 : CertTree := (.branch false t139893 [(2,t139894),(6,t139895),(7,t139896)])
theorem t100768_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,0,0,6,2] [] [] t100768 = true := by
  dsimp only [t100768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139893_ok,t139894_ok,t139895_ok,t139896_ok]
  decide +kernel
def t100767 : CertTree := (.dual 10001 [(556,p 0x5554473143188),(555,p 0x5513c73143188),(3889,p 0x89e318c)] [])
theorem t100767_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,0,0,6,2] [] [] t100767 = true := by
  decide +kernel
def t100766 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t100766_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,0,0,6,2] [9] [] t100766 = true := by
  decide +kernel
def t62237 : CertTree := (.conflictDup 0 3 8 10)
theorem t62237_ok : checkTreeNode 11 72 9 [3,1,6,0,0,5,0,0,8,2] [] [] t62237 = true := by
  decide +kernel
def t62236 : CertTree := (.branch false t100796 [(3,t100797),(4,t100798),(6,t100799),(8,t100800)])
theorem t62236_ok : checkTreeNode 11 72 9 [3,1,6,0,0,5,0,8,0,2] [] [] t62236 = true := by
  dsimp only [t62236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100796_ok,t100797_ok,t100798_ok,t100799_ok,t100800_ok]
  decide +kernel
def t62235 : CertTree := (.branch false t100791 [(3,t100792),(4,t100793),(7,t100794),(8,t100795)])
theorem t62235_ok : checkTreeNode 11 72 9 [3,1,6,0,0,5,8,0,0,2] [] [] t62235 = true := by
  dsimp only [t62235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100791_ok,t100792_ok,t100793_ok,t100794_ok,t100795_ok]
  decide +kernel
def t62234 : CertTree := (.branch false t100786 [(3,t100787),(6,t100788),(7,t100789),(8,t100790)])
theorem t62234_ok : checkTreeNode 11 72 9 [3,1,6,0,8,5,0,0,0,2] [] [] t62234 = true := by
  dsimp only [t62234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100786_ok,t100787_ok,t100788_ok,t100789_ok,t100790_ok]
  decide +kernel
def t62233 : CertTree := (.dual 10000 [(1053,p 0x155511ce61a2948),(526,p 0x154d11ce61a2948),(1053,p 0x154511ce61a2948),(526,p 0x1544f1ce61a2948),(526,p 0x5513c7398294a)] [])
theorem t62233_ok : checkTreeNode 11 72 9 [3,1,6,8,0,5,0,0,0,2] [] [] t62233 = true := by
  decide +kernel
def t62232 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t62232_ok : checkTreeNode 11 72 9 [3,1,6,0,0,5,0,0,0,2] [8] [] t62232 = true := by
  decide +kernel
def t62231 : CertTree := (.branch false t100781 [(2,t100782),(3,t100783),(5,t100784),(6,t100785)])
theorem t62231_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,0,7,6,2] [] [] t62231 = true := by
  dsimp only [t62231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100781_ok,t100782_ok,t100783_ok,t100784_ok,t100785_ok]
  decide +kernel
def t62230 : CertTree := (.branch false t100776 [(2,t100777),(3,t100778),(5,t100779),(7,t100780)])
theorem t62230_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,7,0,6,2] [] [] t62230 = true := by
  dsimp only [t62230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100776_ok,t100777_ok,t100778_ok,t100779_ok,t100780_ok]
  decide +kernel
def t62229 : CertTree := (.branch false t100771 [(2,t100772),(3,t100773),(6,t100774),(7,t100775)])
theorem t62229_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,0,0,6,2] [] [] t62229 = true := by
  dsimp only [t62229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100771_ok,t100772_ok,t100773_ok,t100774_ok,t100775_ok]
  decide +kernel
def t62228 : CertTree := (.branch false t100766 [(2,t100767),(5,t100768),(6,t100769),(7,t100770)])
theorem t62228_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,0,0,6,2] [] [] t62228 = true := by
  dsimp only [t62228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100766_ok,t100767_ok,t100768_ok,t100769_ok,t100770_ok]
  decide +kernel
def t31809 : CertTree := (.branch false t62232 [(3,t62233),(4,t62234),(6,t62235),(7,t62236),(8,t62237)])
theorem t31809_ok : checkTreeNode 11 72 8 [3,1,6,0,0,5,0,0,0,2] [] [] t31809 = true := by
  dsimp only [t31809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62232_ok,t62233_ok,t62234_ok,t62235_ok,t62236_ok,t62237_ok]
  decide +kernel
def t31808 : CertTree := (.advance 8 10 t62231)
theorem t31808_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,7,6,2] [] [] t31808 = true := by
  dsimp only [t31808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62231_ok]
  decide +kernel
def t31807 : CertTree := (.advance 8 10 t62230)
theorem t31807_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,7,0,6,2] [] [] t31807 = true := by
  dsimp only [t31807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62230_ok]
  decide +kernel
def t31806 : CertTree := (.advance 8 10 t62229)
theorem t31806_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,0,0,6,2] [] [] t31806 = true := by
  dsimp only [t31806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62229_ok]
  decide +kernel
def t31805 : CertTree := (.advance 8 10 t62228)
theorem t31805_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,0,0,6,2] [] [] t31805 = true := by
  dsimp only [t31805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62228_ok]
  decide +kernel
def t31804 : CertTree := (.conflictDup 1 3 8 10)
theorem t31804_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,0,0,6,2] [] [] t31804 = true := by
  decide +kernel
def t31803 : CertTree := (.dual 10 [(1,p 0xaaa88e628d2c418820c2),(1,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t31803_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,0,6,2] [7] [] t31803 = true := by
  decide +kernel
def t13331 : CertTree := (.advance 1 3 t31809)
theorem t13331_ok : checkTreeNode 11 72 7 [3,1,6,0,0,5,0,0,0,2] [] [] t13331 = true := by
  dsimp only [t13331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31809_ok]
  decide +kernel
def t13330 : CertTree := (.dual 16 [(2,p 0x2aaa241cc3cd24418820c2),(1,p 0x2aaa239cc34b1c318818c2),(1,p 0x5513c739869218c6),(1,p 0x5511ce7162108)] [])
theorem t13330_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,0,0,2] [6] [] t13330 = true := by
  decide +kernel
def t13329 : CertTree := (.branch false t31803 [(2,t31804),(3,t31805),(5,t31806),(6,t31807),(7,t31808)])
theorem t13329_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,0,6,2] [] [] t13329 = true := by
  dsimp only [t13329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31803_ok,t31804_ok,t31805_ok,t31806_ok,t31807_ok,t31808_ok]
  decide +kernel
end Pure11L72
