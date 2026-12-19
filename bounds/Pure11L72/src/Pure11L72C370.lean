import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230317 : CertTree := (.conflictDup 2 4 7 9)
theorem t230317_ok : checkTreeNode 11 72 18 [7,5,4,17,1,10,3,15,6,2] [] [] t230317 = true := by
  decide +kernel
def t230316 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230316_ok : checkTreeNode 11 72 18 [7,5,4,0,1,10,3,15,6,2] [17] [] t230316 = true := by
  decide +kernel
def t229819 : CertTree := (.branch false t230316 [(3,t230317)])
theorem t229819_ok : checkTreeNode 11 72 17 [7,5,4,0,1,10,3,15,6,2] [] [] t229819 = true := by
  dsimp only [t229819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230316_ok,t230317_ok]
  decide +kernel
def t228441 : CertTree := (.advance 0 3 t229819)
theorem t228441_ok : checkTreeNode 11 72 16 [7,5,4,0,1,10,3,15,6,2] [] [] t228441 = true := by
  dsimp only [t228441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229819_ok]
  decide +kernel
def t228440 : CertTree := (.conflictDup 0 3 3 5)
theorem t228440_ok : checkTreeNode 11 72 16 [7,5,4,15,1,10,3,0,6,2] [] [] t228440 = true := by
  decide +kernel
def t228439 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t228439_ok : checkTreeNode 11 72 16 [7,5,4,0,1,10,3,0,6,2] [15] [] t228439 = true := by
  decide +kernel
def t225746 : CertTree := (.branch false t228439 [(3,t228440),(7,t228441)])
theorem t225746_ok : checkTreeNode 11 72 15 [7,5,4,0,1,10,3,0,6,2] [] [] t225746 = true := by
  dsimp only [t225746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228439_ok,t228440_ok,t228441_ok]
  decide +kernel
def t220186 : CertTree := (.advance 4 7 t225746)
theorem t220186_ok : checkTreeNode 11 72 14 [7,5,4,0,1,10,3,0,6,2] [] [] t220186 = true := by
  dsimp only [t220186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225746_ok]
  decide +kernel
def t220185 : CertTree := (.conflictDup 3 6 7 10)
theorem t220185_ok : checkTreeNode 11 72 14 [6,4,0,8,1,11,3,13,5,2] [] [] t220185 = true := by
  decide +kernel
def t220184 : CertTree := (.conflictDup 0 3 3 7)
theorem t220184_ok : checkTreeNode 11 72 14 [6,4,13,8,1,11,3,0,5,2] [] [] t220184 = true := by
  decide +kernel
def t220183 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220183_ok : checkTreeNode 11 72 14 [6,4,0,8,1,11,3,0,5,2] [13] [] t220183 = true := by
  decide +kernel
def t207381 : CertTree := (.advance 5 7 t220186)
theorem t207381_ok : checkTreeNode 11 72 13 [7,5,4,0,1,10,3,0,6,2] [] [] t207381 = true := by
  dsimp only [t207381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220186_ok]
  decide +kernel
def t207380 : CertTree := (.conflictDup 4 7 7 9)
theorem t207380_ok : checkTreeNode 11 72 13 [6,4,0,8,1,12,3,11,5,2] [] [] t207380 = true := by
  decide +kernel
def t207379 : CertTree := (.conflictDup 1 3 7 9)
theorem t207379_ok : checkTreeNode 11 72 13 [6,4,12,8,1,0,3,11,5,2] [] [] t207379 = true := by
  decide +kernel
def t207378 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207378_ok : checkTreeNode 11 72 13 [6,4,0,8,1,0,3,11,5,2] [12] [] t207378 = true := by
  decide +kernel
def t207377 : CertTree := (.branch false t220183 [(2,t220184),(7,t220185)])
theorem t207377_ok : checkTreeNode 11 72 13 [6,4,0,8,1,11,3,0,5,2] [] [] t207377 = true := by
  dsimp only [t207377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220183_ok,t220184_ok,t220185_ok]
  decide +kernel
def t207376 : CertTree := (.conflictDup 3 6 7 9)
theorem t207376_ok : checkTreeNode 11 72 13 [5,4,0,6,1,12,3,11,8,2] [] [] t207376 = true := by
  decide +kernel
def t207375 : CertTree := (.conflictDup 0 3 7 10)
theorem t207375_ok : checkTreeNode 11 72 13 [5,4,12,6,1,0,3,11,8,2] [] [] t207375 = true := by
  decide +kernel
def t207374 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207374_ok : checkTreeNode 11 72 13 [5,4,0,6,1,0,3,11,8,2] [12] [] t207374 = true := by
  decide +kernel
def t182935 : CertTree := (.advance 0 2 t207381)
theorem t182935_ok : checkTreeNode 11 72 12 [7,5,4,0,1,10,3,0,6,2] [] [] t182935 = true := by
  dsimp only [t182935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207381_ok]
  decide +kernel
def t182934 : CertTree := (.branch false t207378 [(2,t207379),(5,t207380)])
theorem t182934_ok : checkTreeNode 11 72 12 [6,4,0,8,1,0,3,11,5,2] [] [] t182934 = true := by
  dsimp only [t182934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207378_ok,t207379_ok,t207380_ok]
  decide +kernel
def t182933 : CertTree := (.advance 4 6 t207377)
theorem t182933_ok : checkTreeNode 11 72 12 [6,4,0,8,1,11,3,0,5,2] [] [] t182933 = true := by
  dsimp only [t182933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207377_ok]
  decide +kernel
def t182932 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t182932_ok : checkTreeNode 11 72 12 [6,4,11,8,1,0,3,0,5,2] [] [] t182932 = true := by
  decide +kernel
def t182931 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182931_ok : checkTreeNode 11 72 12 [6,4,0,8,1,0,3,0,5,2] [11] [] t182931 = true := by
  decide +kernel
def t182930 : CertTree := (.branch false t207374 [(2,t207375),(5,t207376)])
theorem t182930_ok : checkTreeNode 11 72 12 [5,4,0,6,1,0,3,11,8,2] [] [] t182930 = true := by
  dsimp only [t182930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207374_ok,t207375_ok,t207376_ok]
  decide +kernel
def t182929 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c718828c2)] [])
theorem t182929_ok : checkTreeNode 11 72 12 [5,4,0,6,1,11,3,0,8,2] [] [] t182929 = true := by
  decide +kernel
def t182928 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t182928_ok : checkTreeNode 11 72 12 [5,4,11,6,1,0,3,0,8,2] [] [] t182928 = true := by
  decide +kernel
def t182927 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182927_ok : checkTreeNode 11 72 12 [5,4,0,6,1,0,3,0,8,2] [11] [] t182927 = true := by
  decide +kernel
def t150030 : CertTree := (.conflictDup 0 3 7 9)
theorem t150030_ok : checkTreeNode 11 72 11 [7,5,4,0,1,0,3,10,6,2] [] [] t150030 = true := by
  decide +kernel
def t150029 : CertTree := (.advance 4 6 t182935)
theorem t150029_ok : checkTreeNode 11 72 11 [7,5,4,0,1,10,3,0,6,2] [] [] t150029 = true := by
  dsimp only [t150029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182935_ok]
  decide +kernel
def t150028 : CertTree := (.dual 10000 [(833,p 0x2a520e4483143988),(834,p 0x1521071e398a)] [])
theorem t150028_ok : checkTreeNode 11 72 11 [7,5,4,10,1,0,3,0,6,2] [] [] t150028 = true := by
  decide +kernel
def t150027 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t150027_ok : checkTreeNode 11 72 11 [7,5,4,0,1,0,3,0,6,2] [10] [] t150027 = true := by
  decide +kernel
def t150026 : CertTree := (.branch false t182931 [(2,t182932),(5,t182933),(7,t182934)])
theorem t150026_ok : checkTreeNode 11 72 11 [6,4,0,8,1,0,3,0,5,2] [] [] t150026 = true := by
  dsimp only [t150026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182931_ok,t182932_ok,t182933_ok,t182934_ok]
  decide +kernel
def t150025 : CertTree := (.conflictDup 0 3 7 9)
theorem t150025_ok : checkTreeNode 11 72 11 [7,4,5,0,1,0,3,10,6,2] [] [] t150025 = true := by
  decide +kernel
def t150024 : CertTree := (.conflictDup 0 2 4 6)
theorem t150024_ok : checkTreeNode 11 72 11 [7,4,5,0,1,10,3,0,6,2] [] [] t150024 = true := by
  decide +kernel
def t150023 : CertTree := (.conflictDup 0 2 3 5)
theorem t150023_ok : checkTreeNode 11 72 11 [7,4,5,10,1,0,3,0,6,2] [] [] t150023 = true := by
  decide +kernel
def t150022 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t150022_ok : checkTreeNode 11 72 11 [7,4,5,0,1,0,3,0,6,2] [10] [] t150022 = true := by
  decide +kernel
def t150021 : CertTree := (.conflictDup 0 3 7 9)
theorem t150021_ok : checkTreeNode 11 72 11 [5,4,7,0,1,0,3,10,6,2] [] [] t150021 = true := by
  decide +kernel
def t150020 : CertTree := (.conflictDup 1 3 4 6)
theorem t150020_ok : checkTreeNode 11 72 11 [5,4,7,0,1,10,3,0,6,2] [] [] t150020 = true := by
  decide +kernel
def t150019 : CertTree := (.conflictDup 1 3 3 5)
theorem t150019_ok : checkTreeNode 11 72 11 [5,4,7,10,1,0,3,0,6,2] [] [] t150019 = true := by
  decide +kernel
def t150018 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t150018_ok : checkTreeNode 11 72 11 [5,4,7,0,1,0,3,0,6,2] [10] [] t150018 = true := by
  decide +kernel
def t150017 : CertTree := (.branch false t182927 [(2,t182928),(5,t182929),(7,t182930)])
theorem t150017_ok : checkTreeNode 11 72 11 [5,4,0,6,1,0,3,0,8,2] [] [] t150017 = true := by
  dsimp only [t150017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182927_ok,t182928_ok,t182929_ok,t182930_ok]
  decide +kernel
def t110818 : CertTree := (.conflictDup 0 2 7 9)
theorem t110818_ok : checkTreeNode 11 72 10 [6,8,4,0,1,0,3,9,5,2] [] [] t110818 = true := by
  decide +kernel
def t110817 : CertTree := (.conflictDup 1 3 5 7)
theorem t110817_ok : checkTreeNode 11 72 10 [6,8,4,0,1,9,3,0,5,2] [] [] t110817 = true := by
  decide +kernel
def t110816 : CertTree := (.conflictDup 0 2 2 5)
theorem t110816_ok : checkTreeNode 11 72 10 [6,8,4,9,1,0,3,0,5,2] [] [] t110816 = true := by
  decide +kernel
def t110815 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110815_ok : checkTreeNode 11 72 10 [6,8,4,0,1,0,3,0,5,2] [9] [] t110815 = true := by
  decide +kernel
def t110814 : CertTree := (.branch false t150027 [(3,t150028),(5,t150029),(7,t150030)])
theorem t110814_ok : checkTreeNode 11 72 10 [7,5,4,0,1,0,3,0,6,2] [] [] t110814 = true := by
  dsimp only [t110814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150027_ok,t150028_ok,t150029_ok,t150030_ok]
  decide +kernel
def t110813 : CertTree := (.conflictDup 0 2 6 8)
theorem t110813_ok : checkTreeNode 11 72 10 [5,7,4,0,1,0,3,9,6,2] [] [] t110813 = true := by
  decide +kernel
def t110812 : CertTree := (.conflictDup 0 2 5 7)
theorem t110812_ok : checkTreeNode 11 72 10 [5,7,4,0,1,9,3,0,6,2] [] [] t110812 = true := by
  decide +kernel
def t110811 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143188),(1428,p 0x21081a318a)] [])
theorem t110811_ok : checkTreeNode 11 72 10 [5,7,4,9,1,0,3,0,6,2] [] [] t110811 = true := by
  decide +kernel
def t110810 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110810_ok : checkTreeNode 11 72 10 [5,7,4,0,1,0,3,0,6,2] [9] [] t110810 = true := by
  decide +kernel
def t110809 : CertTree := (.conflictDup 0 2 6 8)
theorem t110809_ok : checkTreeNode 11 72 10 [8,4,6,0,1,0,3,9,5,2] [] [] t110809 = true := by
  decide +kernel
def t110808 : CertTree := (.conflictDup 0 2 5 7)
theorem t110808_ok : checkTreeNode 11 72 10 [8,4,6,0,1,9,3,0,5,2] [] [] t110808 = true := by
  decide +kernel
def t110807 : CertTree := (.conflictDup 1 3 3 5)
theorem t110807_ok : checkTreeNode 11 72 10 [8,4,6,9,1,0,3,0,5,2] [] [] t110807 = true := by
  decide +kernel
def t110806 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110806_ok : checkTreeNode 11 72 10 [8,4,6,0,1,0,3,0,5,2] [9] [] t110806 = true := by
  decide +kernel
def t110805 : CertTree := (.advance 0 2 t150026)
theorem t110805_ok : checkTreeNode 11 72 10 [6,4,0,8,1,0,3,0,5,2] [] [] t110805 = true := by
  dsimp only [t110805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150026_ok]
  decide +kernel
def t110804 : CertTree := (.conflictDup 1 3 6 8)
theorem t110804_ok : checkTreeNode 11 72 10 [6,4,8,0,1,0,3,9,5,2] [] [] t110804 = true := by
  decide +kernel
def t110803 : CertTree := (.conflictDup 1 3 5 7)
theorem t110803_ok : checkTreeNode 11 72 10 [6,4,8,0,1,9,3,0,5,2] [] [] t110803 = true := by
  decide +kernel
def t110802 : CertTree := (.conflictDup 0 2 3 5)
theorem t110802_ok : checkTreeNode 11 72 10 [6,4,8,9,1,0,3,0,5,2] [] [] t110802 = true := by
  decide +kernel
def t110801 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110801_ok : checkTreeNode 11 72 10 [6,4,8,0,1,0,3,0,5,2] [9] [] t110801 = true := by
  decide +kernel
def t110800 : CertTree := (.branch false t150022 [(3,t150023),(5,t150024),(7,t150025)])
theorem t110800_ok : checkTreeNode 11 72 10 [7,4,5,0,1,0,3,0,6,2] [] [] t110800 = true := by
  dsimp only [t110800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150022_ok,t150023_ok,t150024_ok,t150025_ok]
  decide +kernel
def t110799 : CertTree := (.branch false t150018 [(3,t150019),(5,t150020),(7,t150021)])
theorem t110799_ok : checkTreeNode 11 72 10 [5,4,7,0,1,0,3,0,6,2] [] [] t110799 = true := by
  dsimp only [t110799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150018_ok,t150019_ok,t150020_ok,t150021_ok]
  decide +kernel
def t110798 : CertTree := (.advance 8 10 t150017)
theorem t110798_ok : checkTreeNode 11 72 10 [5,4,0,6,1,0,3,0,8,2] [] [] t110798 = true := by
  dsimp only [t110798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150017_ok]
  decide +kernel
def t71126 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71126_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,3,8,5,2] [] [] t71126 = true := by
  decide +kernel
def t71125 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t71125_ok : checkTreeNode 11 72 9 [6,0,4,0,1,8,3,0,5,2] [] [] t71125 = true := by
  decide +kernel
def t71124 : CertTree := (.dual 6 [(1,p 0x2a520e3c7314318818c3161882)] [])
theorem t71124_ok : checkTreeNode 11 72 9 [6,0,4,8,1,0,3,0,5,2] [] [] t71124 = true := by
  decide +kernel
def t71123 : CertTree := (.branch false t110815 [(3,t110816),(5,t110817),(7,t110818)])
theorem t71123_ok : checkTreeNode 11 72 9 [6,8,4,0,1,0,3,0,5,2] [] [] t71123 = true := by
  dsimp only [t71123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110815_ok,t110816_ok,t110817_ok,t110818_ok]
  decide +kernel
def t71122 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71122_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,3,0,5,2] [8] [] t71122 = true := by
  decide +kernel
def t71121 : CertTree := (.advance 1 3 t110814)
theorem t71121_ok : checkTreeNode 11 72 9 [7,5,4,0,1,0,3,0,6,2] [] [] t71121 = true := by
  dsimp only [t71121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110814_ok]
  decide +kernel
def t71120 : CertTree := (.branch false t110810 [(3,t110811),(5,t110812),(7,t110813)])
theorem t71120_ok : checkTreeNode 11 72 9 [5,7,4,0,1,0,3,0,6,2] [] [] t71120 = true := by
  dsimp only [t71120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110810_ok,t110811_ok,t110812_ok,t110813_ok]
  decide +kernel
def t71119 : CertTree := (.conflictDup 0 3 7 9)
theorem t71119_ok : checkTreeNode 11 72 9 [5,6,4,0,1,0,3,8,7,2] [] [] t71119 = true := by
  decide +kernel
def t71118 : CertTree := (.conflictDup 4 6 8 10)
theorem t71118_ok : checkTreeNode 11 72 9 [5,6,4,0,1,8,3,0,7,2] [] [] t71118 = true := by
  decide +kernel
def t71117 : CertTree := (.conflictDup 3 5 8 10)
theorem t71117_ok : checkTreeNode 11 72 9 [5,6,4,8,1,0,3,0,7,2] [] [] t71117 = true := by
  decide +kernel
def t71116 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t71116_ok : checkTreeNode 11 72 9 [5,6,4,0,1,0,3,0,7,2] [8] [] t71116 = true := by
  decide +kernel
def t71115 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t71115_ok : checkTreeNode 11 72 9 [0,4,6,0,1,0,3,8,5,2] [] [] t71115 = true := by
  decide +kernel
def t71114 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t71114_ok : checkTreeNode 11 72 9 [0,4,6,0,1,8,3,0,5,2] [] [] t71114 = true := by
  decide +kernel
def t71113 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t71113_ok : checkTreeNode 11 72 9 [0,4,6,8,1,0,3,0,5,2] [] [] t71113 = true := by
  decide +kernel
def t71112 : CertTree := (.branch false t110806 [(3,t110807),(5,t110808),(7,t110809)])
theorem t71112_ok : checkTreeNode 11 72 9 [8,4,6,0,1,0,3,0,5,2] [] [] t71112 = true := by
  dsimp only [t71112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110806_ok,t110807_ok,t110808_ok,t110809_ok]
  decide +kernel
def t71111 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t71111_ok : checkTreeNode 11 72 9 [0,4,6,0,1,0,3,0,5,2] [8] [] t71111 = true := by
  decide +kernel
def t71110 : CertTree := (.dual 10001 [(1667,p 0x78e628b2c318818c2),(833,p 0x3c731458e18c4),(833,p 0x2908)] [])
theorem t71110_ok : checkTreeNode 11 72 9 [6,4,0,0,1,0,3,8,5,2] [] [] t71110 = true := by
  decide +kernel
def t71109 : CertTree := (.dual 2 [(1,p 0x44841c58e18c4)] [])
theorem t71109_ok : checkTreeNode 11 72 9 [6,4,0,0,1,8,3,0,5,2] [] [] t71109 = true := by
  decide +kernel
def t71108 : CertTree := (.advance 3 5 t110805)
theorem t71108_ok : checkTreeNode 11 72 9 [6,4,0,8,1,0,3,0,5,2] [] [] t71108 = true := by
  dsimp only [t71108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110805_ok]
  decide +kernel
def t71107 : CertTree := (.branch false t110801 [(3,t110802),(5,t110803),(7,t110804)])
theorem t71107_ok : checkTreeNode 11 72 9 [6,4,8,0,1,0,3,0,5,2] [] [] t71107 = true := by
  dsimp only [t71107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110801_ok,t110802_ok,t110803_ok,t110804_ok]
  decide +kernel
def t71106 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71106_ok : checkTreeNode 11 72 9 [6,4,0,0,1,0,3,0,5,2] [8] [] t71106 = true := by
  decide +kernel
def t71105 : CertTree := (.advance 1 3 t110800)
theorem t71105_ok : checkTreeNode 11 72 9 [7,4,5,0,1,0,3,0,6,2] [] [] t71105 = true := by
  dsimp only [t71105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110800_ok]
  decide +kernel
def t71104 : CertTree := (.advance 0 2 t110799)
theorem t71104_ok : checkTreeNode 11 72 9 [5,4,7,0,1,0,3,0,6,2] [] [] t71104 = true := by
  dsimp only [t71104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110799_ok]
  decide +kernel
def t71103 : CertTree := (.advance 0 2 t110798)
theorem t71103_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,3,0,8,2] [] [] t71103 = true := by
  dsimp only [t71103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110798_ok]
  decide +kernel
def t71102 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t71102_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,3,8,0,2] [] [] t71102 = true := by
  decide +kernel
def t71101 : CertTree := (.conflictDup 0 2 4 6)
theorem t71101_ok : checkTreeNode 11 72 9 [5,4,0,6,1,8,3,0,0,2] [] [] t71101 = true := by
  decide +kernel
def t71100 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t71100_ok : checkTreeNode 11 72 9 [5,4,8,6,1,0,3,0,0,2] [] [] t71100 = true := by
  decide +kernel
def t71099 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71099_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,3,0,0,2] [8] [] t71099 = true := by
  decide +kernel
def t39170 : CertTree := (.branch false t71122 [(1,t71123),(3,t71124),(5,t71125),(7,t71126)])
theorem t39170_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,3,0,5,2] [] [] t39170 = true := by
  dsimp only [t39170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71122_ok,t71123_ok,t71124_ok,t71125_ok,t71126_ok]
  decide +kernel
def t39169 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t39169_ok : checkTreeNode 11 72 8 [0,5,4,0,1,0,3,7,6,2] [] [] t39169 = true := by
  decide +kernel
def t39168 : CertTree := (.conflictDup 4 6 8 10)
theorem t39168_ok : checkTreeNode 11 72 8 [0,5,4,0,1,7,3,0,6,2] [] [] t39168 = true := by
  decide +kernel
def t39167 : CertTree := (.conflictDup 3 5 8 10)
theorem t39167_ok : checkTreeNode 11 72 8 [0,5,4,7,1,0,3,0,6,2] [] [] t39167 = true := by
  decide +kernel
def t39166 : CertTree := (.advance 8 10 t71121)
theorem t39166_ok : checkTreeNode 11 72 8 [7,5,4,0,1,0,3,0,6,2] [] [] t39166 = true := by
  dsimp only [t39166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71121_ok]
  decide +kernel
def t39165 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t39165_ok : checkTreeNode 11 72 8 [0,5,4,0,1,0,3,0,6,2] [7] [] t39165 = true := by
  decide +kernel
def t39164 : CertTree := (.conflictDup 1 3 8 10)
theorem t39164_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,3,0,7,2] [] [] t39164 = true := by
  decide +kernel
def t39163 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t39163_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,3,7,0,2] [] [] t39163 = true := by
  decide +kernel
def t39162 : CertTree := (.conflictDup 0 2 4 7)
theorem t39162_ok : checkTreeNode 11 72 8 [6,5,4,0,1,7,3,0,0,2] [] [] t39162 = true := by
  decide +kernel
def t39161 : CertTree := (.conflictDup 0 2 2 4)
theorem t39161_ok : checkTreeNode 11 72 8 [6,5,4,7,1,0,3,0,0,2] [] [] t39161 = true := by
  decide +kernel
def t39160 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t39160_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,3,0,0,2] [7] [] t39160 = true := by
  decide +kernel
def t39159 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t39159_ok : checkTreeNode 11 72 8 [5,0,4,0,1,0,3,7,6,2] [] [] t39159 = true := by
  decide +kernel
def t39158 : CertTree := (.conflictDup 4 6 8 10)
theorem t39158_ok : checkTreeNode 11 72 8 [5,0,4,0,1,7,3,0,6,2] [] [] t39158 = true := by
  decide +kernel
def t39157 : CertTree := (.conflictDup 3 5 8 10)
theorem t39157_ok : checkTreeNode 11 72 8 [5,0,4,7,1,0,3,0,6,2] [] [] t39157 = true := by
  decide +kernel
def t39156 : CertTree := (.advance 8 10 t71120)
theorem t39156_ok : checkTreeNode 11 72 8 [5,7,4,0,1,0,3,0,6,2] [] [] t39156 = true := by
  dsimp only [t39156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71120_ok]
  decide +kernel
def t39155 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t39155_ok : checkTreeNode 11 72 8 [5,0,4,0,1,0,3,0,6,2] [7] [] t39155 = true := by
  decide +kernel
def t39154 : CertTree := (.branch false t71116 [(3,t71117),(5,t71118),(7,t71119)])
theorem t39154_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,3,0,7,2] [] [] t39154 = true := by
  dsimp only [t39154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71116_ok,t71117_ok,t71118_ok,t71119_ok]
  decide +kernel
def t39153 : CertTree := (.conflictDup 1 3 6 8)
theorem t39153_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,3,7,0,2] [] [] t39153 = true := by
  decide +kernel
def t39152 : CertTree := (.conflictDup 1 3 5 7)
theorem t39152_ok : checkTreeNode 11 72 8 [5,6,4,0,1,7,3,0,0,2] [] [] t39152 = true := by
  decide +kernel
def t39151 : CertTree := (.conflictDup 0 2 2 4)
theorem t39151_ok : checkTreeNode 11 72 8 [5,6,4,7,1,0,3,0,0,2] [] [] t39151 = true := by
  decide +kernel
def t39150 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t39150_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,3,0,0,2] [7] [] t39150 = true := by
  decide +kernel
def t39149 : CertTree := (.branch false t71111 [(0,t71112),(3,t71113),(5,t71114),(7,t71115)])
theorem t39149_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,3,0,5,2] [] [] t39149 = true := by
  dsimp only [t39149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71111_ok,t71112_ok,t71113_ok,t71114_ok,t71115_ok]
  decide +kernel
def t39148 : CertTree := (.branch false t71106 [(2,t71107),(3,t71108),(5,t71109),(7,t71110)])
theorem t39148_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,3,0,5,2] [] [] t39148 = true := by
  dsimp only [t39148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71106_ok,t71107_ok,t71108_ok,t71109_ok,t71110_ok]
  decide +kernel
def t39147 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t39147_ok : checkTreeNode 11 72 8 [0,4,5,0,1,0,3,7,6,2] [] [] t39147 = true := by
  decide +kernel
def t39146 : CertTree := (.conflictDup 4 6 8 10)
theorem t39146_ok : checkTreeNode 11 72 8 [0,4,5,0,1,7,3,0,6,2] [] [] t39146 = true := by
  decide +kernel
def t39145 : CertTree := (.conflictDup 3 5 8 10)
theorem t39145_ok : checkTreeNode 11 72 8 [0,4,5,7,1,0,3,0,6,2] [] [] t39145 = true := by
  decide +kernel
def t39144 : CertTree := (.advance 8 10 t71105)
theorem t39144_ok : checkTreeNode 11 72 8 [7,4,5,0,1,0,3,0,6,2] [] [] t39144 = true := by
  dsimp only [t39144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71105_ok]
  decide +kernel
def t39143 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t39143_ok : checkTreeNode 11 72 8 [0,4,5,0,1,0,3,0,6,2] [7] [] t39143 = true := by
  decide +kernel
def t39142 : CertTree := (.conflictDup 1 3 8 10)
theorem t39142_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,3,0,7,2] [] [] t39142 = true := by
  decide +kernel
def t39141 : CertTree := (.conflictDup 0 2 6 8)
theorem t39141_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,3,7,0,2] [] [] t39141 = true := by
  decide +kernel
def t39140 : CertTree := (.conflictDup 0 2 5 7)
theorem t39140_ok : checkTreeNode 11 72 8 [6,4,5,0,1,7,3,0,0,2] [] [] t39140 = true := by
  decide +kernel
def t39139 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t39139_ok : checkTreeNode 11 72 8 [6,4,5,7,1,0,3,0,0,2] [] [] t39139 = true := by
  decide +kernel
def t39138 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t39138_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,3,0,0,2] [7] [] t39138 = true := by
  decide +kernel
def t39137 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t39137_ok : checkTreeNode 11 72 8 [5,4,0,0,1,0,3,7,6,2] [] [] t39137 = true := by
  decide +kernel
def t39136 : CertTree := (.conflictDup 4 6 8 10)
theorem t39136_ok : checkTreeNode 11 72 8 [5,4,0,0,1,7,3,0,6,2] [] [] t39136 = true := by
  decide +kernel
def t39135 : CertTree := (.conflictDup 3 5 8 10)
theorem t39135_ok : checkTreeNode 11 72 8 [5,4,0,7,1,0,3,0,6,2] [] [] t39135 = true := by
  decide +kernel
def t39134 : CertTree := (.advance 8 10 t71104)
theorem t39134_ok : checkTreeNode 11 72 8 [5,4,7,0,1,0,3,0,6,2] [] [] t39134 = true := by
  dsimp only [t39134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71104_ok]
  decide +kernel
def t39133 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t39133_ok : checkTreeNode 11 72 8 [5,4,0,0,1,0,3,0,6,2] [7] [] t39133 = true := by
  decide +kernel
def t39132 : CertTree := (.branch false t71099 [(2,t71100),(5,t71101),(7,t71102),(8,t71103)])
theorem t39132_ok : checkTreeNode 11 72 8 [5,4,0,6,1,0,3,0,0,2] [] [] t39132 = true := by
  dsimp only [t39132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71099_ok,t71100_ok,t71101_ok,t71102_ok,t71103_ok]
  decide +kernel
def t39131 : CertTree := (.conflictDup 0 2 8 10)
theorem t39131_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,3,0,7,2] [] [] t39131 = true := by
  decide +kernel
def t39130 : CertTree := (.conflictDup 1 3 6 8)
theorem t39130_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,3,7,0,2] [] [] t39130 = true := by
  decide +kernel
def t39129 : CertTree := (.conflictDup 1 3 5 7)
theorem t39129_ok : checkTreeNode 11 72 8 [5,4,6,0,1,7,3,0,0,2] [] [] t39129 = true := by
  decide +kernel
def t39128 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t39128_ok : checkTreeNode 11 72 8 [5,4,6,7,1,0,3,0,0,2] [] [] t39128 = true := by
  decide +kernel
def t39127 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t39127_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,3,0,0,2] [7] [] t39127 = true := by
  decide +kernel
def t18900 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18900_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,3,6,5,2] [] [] t18900 = true := by
  decide +kernel
def t18899 : CertTree := (.conflictDup 4 6 8 10)
theorem t18899_ok : checkTreeNode 11 72 7 [0,0,4,0,1,6,3,0,5,2] [] [] t18899 = true := by
  decide +kernel
def t18898 : CertTree := (.conflictDup 3 5 8 10)
theorem t18898_ok : checkTreeNode 11 72 7 [0,0,4,6,1,0,3,0,5,2] [] [] t18898 = true := by
  decide +kernel
def t18897 : CertTree := (.dual 9999 [(476,p 0x54a41ca94628f1c830c410b),(476,p 0x54a41c78e628b14830a4107),(238,p 0x2a520e3c731458a4187),(5477,p 0x3)] [])
theorem t18897_ok : checkTreeNode 11 72 7 [0,6,4,0,1,0,3,0,5,2] [] [] t18897 = true := by
  decide +kernel
def t18896 : CertTree := (.advance 8 10 t39170)
theorem t18896_ok : checkTreeNode 11 72 7 [6,0,4,0,1,0,3,0,5,2] [] [] t18896 = true := by
  dsimp only [t18896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39170_ok]
  decide +kernel
def t18895 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18895_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,3,0,5,2] [6] [] t18895 = true := by
  decide +kernel
def t18894 : CertTree := (.branch false t39165 [(0,t39166),(3,t39167),(5,t39168),(7,t39169)])
theorem t18894_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,3,0,6,2] [] [] t18894 = true := by
  dsimp only [t18894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39165_ok,t39166_ok,t39167_ok,t39168_ok,t39169_ok]
  decide +kernel
def t18893 : CertTree := (.conflictDup 1 3 6 8)
theorem t18893_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,3,6,0,2] [] [] t18893 = true := by
  decide +kernel
def t18892 : CertTree := (.conflictDup 1 3 5 7)
theorem t18892_ok : checkTreeNode 11 72 7 [0,5,4,0,1,6,3,0,0,2] [] [] t18892 = true := by
  decide +kernel
def t18891 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t18891_ok : checkTreeNode 11 72 7 [0,5,4,6,1,0,3,0,0,2] [] [] t18891 = true := by
  decide +kernel
def t18890 : CertTree := (.branch false t39160 [(3,t39161),(5,t39162),(7,t39163),(8,t39164)])
theorem t18890_ok : checkTreeNode 11 72 7 [6,5,4,0,1,0,3,0,0,2] [] [] t18890 = true := by
  dsimp only [t18890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39160_ok,t39161_ok,t39162_ok,t39163_ok,t39164_ok]
  decide +kernel
def t18889 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18889_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,3,0,0,2] [6] [] t18889 = true := by
  decide +kernel
def t18888 : CertTree := (.branch false t39155 [(1,t39156),(3,t39157),(5,t39158),(7,t39159)])
theorem t18888_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,3,0,6,2] [] [] t18888 = true := by
  dsimp only [t18888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39155_ok,t39156_ok,t39157_ok,t39158_ok,t39159_ok]
  decide +kernel
def t18887 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18887_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,3,6,0,2] [] [] t18887 = true := by
  decide +kernel
def t18886 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18886_ok : checkTreeNode 11 72 7 [5,0,4,0,1,6,3,0,0,2] [] [] t18886 = true := by
  decide +kernel
def t18885 : CertTree := (.dual 16 [(1,p 0xaaa520e448314398818c3162882),(1,p 0xaaa520e3c7314398818c3162882),(1,p 0xaa2420e)] [])
theorem t18885_ok : checkTreeNode 11 72 7 [5,0,4,6,1,0,3,0,0,2] [] [] t18885 = true := by
  decide +kernel
def t18884 : CertTree := (.branch false t39150 [(3,t39151),(5,t39152),(7,t39153),(8,t39154)])
theorem t18884_ok : checkTreeNode 11 72 7 [5,6,4,0,1,0,3,0,0,2] [] [] t18884 = true := by
  dsimp only [t18884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39150_ok,t39151_ok,t39152_ok,t39153_ok,t39154_ok]
  decide +kernel
def t18883 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18883_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,3,0,0,2] [6] [] t18883 = true := by
  decide +kernel
def t18882 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t18882_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,3,6,5,2] [] [] t18882 = true := by
  decide +kernel
def t18881 : CertTree := (.conflictDup 4 6 8 10)
theorem t18881_ok : checkTreeNode 11 72 7 [0,4,0,0,1,6,3,0,5,2] [] [] t18881 = true := by
  decide +kernel
def t18880 : CertTree := (.conflictDup 3 5 8 10)
theorem t18880_ok : checkTreeNode 11 72 7 [0,4,0,6,1,0,3,0,5,2] [] [] t18880 = true := by
  decide +kernel
def t18879 : CertTree := (.advance 8 10 t39149)
theorem t18879_ok : checkTreeNode 11 72 7 [0,4,6,0,1,0,3,0,5,2] [] [] t18879 = true := by
  dsimp only [t18879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39149_ok]
  decide +kernel
def t18878 : CertTree := (.advance 8 10 t39148)
theorem t18878_ok : checkTreeNode 11 72 7 [6,4,0,0,1,0,3,0,5,2] [] [] t18878 = true := by
  dsimp only [t18878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39148_ok]
  decide +kernel
def t18877 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18877_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,3,0,5,2] [6] [] t18877 = true := by
  decide +kernel
def t18876 : CertTree := (.branch false t39143 [(0,t39144),(3,t39145),(5,t39146),(7,t39147)])
theorem t18876_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,3,0,6,2] [] [] t18876 = true := by
  dsimp only [t18876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39143_ok,t39144_ok,t39145_ok,t39146_ok,t39147_ok]
  decide +kernel
def t18875 : CertTree := (.conflictDup 1 3 6 8)
theorem t18875_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,3,6,0,2] [] [] t18875 = true := by
  decide +kernel
def t18874 : CertTree := (.conflictDup 1 3 5 7)
theorem t18874_ok : checkTreeNode 11 72 7 [0,4,5,0,1,6,3,0,0,2] [] [] t18874 = true := by
  decide +kernel
def t18873 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t18873_ok : checkTreeNode 11 72 7 [0,4,5,6,1,0,3,0,0,2] [] [] t18873 = true := by
  decide +kernel
def t18872 : CertTree := (.branch false t39138 [(3,t39139),(5,t39140),(7,t39141),(8,t39142)])
theorem t18872_ok : checkTreeNode 11 72 7 [6,4,5,0,1,0,3,0,0,2] [] [] t18872 = true := by
  dsimp only [t18872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39138_ok,t39139_ok,t39140_ok,t39141_ok,t39142_ok]
  decide +kernel
def t18871 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18871_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,3,0,0,2] [6] [] t18871 = true := by
  decide +kernel
def t18870 : CertTree := (.branch false t39133 [(2,t39134),(3,t39135),(5,t39136),(7,t39137)])
theorem t18870_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,3,0,6,2] [] [] t18870 = true := by
  dsimp only [t18870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39133_ok,t39134_ok,t39135_ok,t39136_ok,t39137_ok]
  decide +kernel
def t18869 : CertTree := (.conflictDup 0 2 6 8)
theorem t18869_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,3,6,0,2] [] [] t18869 = true := by
  decide +kernel
def t18868 : CertTree := (.conflictDup 0 2 5 7)
theorem t18868_ok : checkTreeNode 11 72 7 [5,4,0,0,1,6,3,0,0,2] [] [] t18868 = true := by
  decide +kernel
def t18867 : CertTree := (.advance 3 5 t39132)
theorem t18867_ok : checkTreeNode 11 72 7 [5,4,0,6,1,0,3,0,0,2] [] [] t18867 = true := by
  dsimp only [t18867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39132_ok]
  decide +kernel
def t18866 : CertTree := (.branch false t39127 [(3,t39128),(5,t39129),(7,t39130),(8,t39131)])
theorem t18866_ok : checkTreeNode 11 72 7 [5,4,6,0,1,0,3,0,0,2] [] [] t18866 = true := by
  dsimp only [t18866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39127_ok,t39128_ok,t39129_ok,t39130_ok,t39131_ok]
  decide +kernel
def t18865 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18865_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,3,0,0,2] [6] [] t18865 = true := by
  decide +kernel
def t6886 : CertTree := (.branch false t18895 [(0,t18896),(1,t18897),(3,t18898),(5,t18899),(7,t18900)])
theorem t6886_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,3,0,5,2] [] [] t6886 = true := by
  dsimp only [t6886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18895_ok,t18896_ok,t18897_ok,t18898_ok,t18899_ok,t18900_ok]
  decide +kernel
def t6885 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6885_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,3,5,0,2] [] [] t6885 = true := by
  decide +kernel
def t6884 : CertTree := (.dual 9998 [(714,p 0x1554a41c520c29051e390634d),(1429,p 0x2a4210143)] [])
theorem t6884_ok : checkTreeNode 11 72 6 [0,0,4,0,1,5,3,0,0,2] [] [] t6884 = true := by
  decide +kernel
def t6883 : CertTree := (.dual 9999 [(833,p 0x1554a41c98e628631031862c9),(417,p 0x1554941c88c62863103186249),(208,p 0x55521071e318a249),(209,p 0xa4a4318c1c3),(416,p 0x149483),(3542,p 0x3)] [])
theorem t6883_ok : checkTreeNode 11 72 6 [0,0,4,5,1,0,3,0,0,2] [] [] t6883 = true := by
  decide +kernel
def t6882 : CertTree := (.branch false t18889 [(0,t18890),(3,t18891),(5,t18892),(7,t18893),(8,t18894)])
theorem t6882_ok : checkTreeNode 11 72 6 [0,5,4,0,1,0,3,0,0,2] [] [] t6882 = true := by
  dsimp only [t6882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18889_ok,t18890_ok,t18891_ok,t18892_ok,t18893_ok,t18894_ok]
  decide +kernel
def t6881 : CertTree := (.branch false t18883 [(1,t18884),(3,t18885),(5,t18886),(7,t18887),(8,t18888)])
theorem t6881_ok : checkTreeNode 11 72 6 [5,0,4,0,1,0,3,0,0,2] [] [] t6881 = true := by
  dsimp only [t6881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18883_ok,t18884_ok,t18885_ok,t18886_ok,t18887_ok,t18888_ok]
  decide +kernel
def t6880 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t6880_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,3,0,0,2] [5] [] t6880 = true := by
  decide +kernel
def t6879 : CertTree := (.branch false t18877 [(0,t18878),(2,t18879),(3,t18880),(5,t18881),(7,t18882)])
theorem t6879_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,3,0,5,2] [] [] t6879 = true := by
  dsimp only [t6879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18877_ok,t18878_ok,t18879_ok,t18880_ok,t18881_ok,t18882_ok]
  decide +kernel
def t6878 : CertTree := (.dual 10002 [(1333,p 0x15292814939120c51a58a3107),(334,p 0x15292814938d18c5163863105)] [])
theorem t6878_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,3,5,0,2] [] [] t6878 = true := by
  decide +kernel
def t6877 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t6877_ok : checkTreeNode 11 72 6 [0,4,0,0,1,5,3,0,0,2] [] [] t6877 = true := by
  decide +kernel
def t6876 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t6876_ok : checkTreeNode 11 72 6 [0,4,0,5,1,0,3,0,0,2] [] [] t6876 = true := by
  decide +kernel
def t6875 : CertTree := (.branch false t18871 [(0,t18872),(3,t18873),(5,t18874),(7,t18875),(8,t18876)])
theorem t6875_ok : checkTreeNode 11 72 6 [0,4,5,0,1,0,3,0,0,2] [] [] t6875 = true := by
  dsimp only [t6875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18871_ok,t18872_ok,t18873_ok,t18874_ok,t18875_ok,t18876_ok]
  decide +kernel
def t6874 : CertTree := (.branch false t18865 [(2,t18866),(3,t18867),(5,t18868),(7,t18869),(8,t18870)])
theorem t6874_ok : checkTreeNode 11 72 6 [5,4,0,0,1,0,3,0,0,2] [] [] t6874 = true := by
  dsimp only [t6874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18865_ok,t18866_ok,t18867_ok,t18868_ok,t18869_ok,t18870_ok]
  decide +kernel
def t6873 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t6873_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,3,0,0,2] [5] [] t6873 = true := by
  decide +kernel
def t1957 : CertTree := (.dual 10002 [(1176,p 0x2a5250292722418a34b2c7),(295,p 0x2a5250292722418a2cb1c7),(294,p 0x2a52502c7145),(1176,p 0x143)] [])
theorem t1957_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,3,4,0,2] [] [] t1957 = true := by
  decide +kernel
def t1956 : CertTree := (.dual 10006 [(313,p 0x2aa94838a418520a3cf2cb),(312,p 0x2aa94838a418420a3cd2cb),(313,p 0x2aa94838a418420a3cd2c7),(937,p 0x149487143),(5000,p 0x3)] [])
theorem t1956_ok : checkTreeNode 11 72 5 [0,0,0,0,1,4,3,0,0,2] [] [] t1956 = true := by
  decide +kernel
def t1955 : CertTree := (.dual 10000 [(1111,p 0x2aa94839120c510620b2cb),(1111,p 0x5252143),(3334,p 0x3)] [])
theorem t1955_ok : checkTreeNode 11 72 5 [0,0,0,4,1,0,3,0,0,2] [] [] t1955 = true := by
  decide +kernel
def t1954 : CertTree := (.branch false t6880 [(0,t6881),(1,t6882),(3,t6883),(5,t6884),(7,t6885),(8,t6886)])
theorem t1954_ok : checkTreeNode 11 72 5 [0,0,4,0,1,0,3,0,0,2] [] [] t1954 = true := by
  dsimp only [t1954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6880_ok,t6881_ok,t6882_ok,t6883_ok,t6884_ok,t6885_ok,t6886_ok]
  decide +kernel
def t1953 : CertTree := (.branch false t6873 [(0,t6874),(2,t6875),(3,t6876),(5,t6877),(7,t6878),(8,t6879)])
theorem t1953_ok : checkTreeNode 11 72 5 [0,4,0,0,1,0,3,0,0,2] [] [] t1953 = true := by
  dsimp only [t1953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6873_ok,t6874_ok,t6875_ok,t6876_ok,t6877_ok,t6878_ok,t6879_ok]
  decide +kernel
end Pure11L72
