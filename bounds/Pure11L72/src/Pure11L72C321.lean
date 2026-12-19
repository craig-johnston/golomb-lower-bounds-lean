import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t219183 : CertTree := (.conflictDup 0 3 6 10)
theorem t219183_ok : checkTreeNode 11 72 14 [6,11,8,1,0,4,13,7,3,2] [] [] t219183 = true := by
  decide +kernel
def t219182 : CertTree := (.conflictDup 0 2 4 6)
theorem t219182_ok : checkTreeNode 11 72 14 [6,11,8,1,13,4,0,7,3,2] [] [] t219182 = true := by
  decide +kernel
def t219181 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t219181_ok : checkTreeNode 11 72 14 [6,11,8,1,0,4,0,7,3,2] [13] [] t219181 = true := by
  decide +kernel
def t205712 : CertTree := (.branch false t219181 [(4,t219182),(6,t219183)])
theorem t205712_ok : checkTreeNode 11 72 13 [6,11,8,1,0,4,0,7,3,2] [] [] t205712 = true := by
  dsimp only [t205712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219181_ok,t219182_ok,t219183_ok]
  decide +kernel
def t180827 : CertTree := (.conflictDup 5 7 7 9)
theorem t180827_ok : checkTreeNode 11 72 12 [7,6,0,1,8,10,4,11,3,2] [] [] t180827 = true := by
  decide +kernel
def t180826 : CertTree := (.conflictDup 1 4 4 6)
theorem t180826_ok : checkTreeNode 11 72 12 [7,6,11,1,8,10,4,0,3,2] [] [] t180826 = true := by
  decide +kernel
def t180825 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180825_ok : checkTreeNode 11 72 12 [7,6,0,1,8,10,4,0,3,2] [11] [] t180825 = true := by
  decide +kernel
def t180824 : CertTree := (.conflictDup 1 3 7 10)
theorem t180824_ok : checkTreeNode 11 72 12 [6,9,7,1,0,10,4,11,3,2] [] [] t180824 = true := by
  decide +kernel
def t180823 : CertTree := (.conflictDup 0 3 3 6)
theorem t180823_ok : checkTreeNode 11 72 12 [6,9,7,1,11,10,4,0,3,2] [] [] t180823 = true := by
  decide +kernel
def t180822 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180822_ok : checkTreeNode 11 72 12 [6,9,7,1,0,10,4,0,3,2] [11] [] t180822 = true := by
  decide +kernel
def t180821 : CertTree := (.conflictDup 3 6 6 9)
theorem t180821_ok : checkTreeNode 11 72 12 [6,7,0,1,9,8,4,11,3,2] [] [] t180821 = true := by
  decide +kernel
def t180820 : CertTree := (.conflictDup 2 4 5 7)
theorem t180820_ok : checkTreeNode 11 72 12 [6,7,11,1,9,8,4,0,3,2] [] [] t180820 = true := by
  decide +kernel
def t180819 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180819_ok : checkTreeNode 11 72 12 [6,7,0,1,9,8,4,0,3,2] [11] [] t180819 = true := by
  decide +kernel
def t180818 : CertTree := (.conflictDup 1 3 7 10)
theorem t180818_ok : checkTreeNode 11 72 12 [6,7,9,1,0,8,4,11,3,2] [] [] t180818 = true := by
  decide +kernel
def t180817 : CertTree := (.conflictDup 3 5 5 7)
theorem t180817_ok : checkTreeNode 11 72 12 [6,7,9,1,11,8,4,0,3,2] [] [] t180817 = true := by
  decide +kernel
def t180816 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180816_ok : checkTreeNode 11 72 12 [6,7,9,1,0,8,4,0,3,2] [11] [] t180816 = true := by
  decide +kernel
def t180815 : CertTree := (.conflictDup 5 7 7 9)
theorem t180815_ok : checkTreeNode 11 72 12 [6,7,0,1,8,10,4,11,3,2] [] [] t180815 = true := by
  decide +kernel
def t180814 : CertTree := (.conflictDup 1 3 4 6)
theorem t180814_ok : checkTreeNode 11 72 12 [6,7,11,1,8,10,4,0,3,2] [] [] t180814 = true := by
  decide +kernel
def t180813 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180813_ok : checkTreeNode 11 72 12 [6,7,0,1,8,10,4,0,3,2] [11] [] t180813 = true := by
  decide +kernel
def t180812 : CertTree := (.conflictDup 1 4 7 10)
theorem t180812_ok : checkTreeNode 11 72 12 [6,7,8,1,0,10,4,11,3,2] [] [] t180812 = true := by
  decide +kernel
def t180811 : CertTree := (.conflictDup 0 3 4 6)
theorem t180811_ok : checkTreeNode 11 72 12 [6,7,8,1,11,10,4,0,3,2] [] [] t180811 = true := by
  decide +kernel
def t180810 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180810_ok : checkTreeNode 11 72 12 [6,7,8,1,0,10,4,0,3,2] [11] [] t180810 = true := by
  decide +kernel
def t180809 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082)] [])
theorem t180809_ok : checkTreeNode 11 72 12 [6,0,8,1,0,4,11,7,3,2] [] [] t180809 = true := by
  decide +kernel
def t180808 : CertTree := (.conflictDup 3 5 7 10)
theorem t180808_ok : checkTreeNode 11 72 12 [6,0,8,1,11,4,0,7,3,2] [] [] t180808 = true := by
  decide +kernel
def t180807 : CertTree := (.advance 7 10 t205712)
theorem t180807_ok : checkTreeNode 11 72 12 [6,11,8,1,0,4,0,7,3,2] [] [] t180807 = true := by
  dsimp only [t180807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205712_ok]
  decide +kernel
def t180806 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t180806_ok : checkTreeNode 11 72 12 [6,0,8,1,0,4,0,7,3,2] [11] [] t180806 = true := by
  decide +kernel
def t180805 : CertTree := (.conflictDup 0 3 6 9)
theorem t180805_ok : checkTreeNode 11 72 12 [6,10,7,1,0,4,11,9,3,2] [] [] t180805 = true := by
  decide +kernel
def t180804 : CertTree := (.conflictDup 3 5 7 9)
theorem t180804_ok : checkTreeNode 11 72 12 [6,10,7,1,11,4,0,9,3,2] [] [] t180804 = true := by
  decide +kernel
def t180803 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t180803_ok : checkTreeNode 11 72 12 [6,10,7,1,0,4,0,9,3,2] [11] [] t180803 = true := by
  decide +kernel
def t180802 : CertTree := (.conflictDup 1 3 7 10)
theorem t180802_ok : checkTreeNode 11 72 12 [6,9,7,1,0,4,10,11,3,2] [] [] t180802 = true := by
  decide +kernel
def t180801 : CertTree := (.conflictDup 0 2 4 6)
theorem t180801_ok : checkTreeNode 11 72 12 [6,9,7,1,11,4,10,0,3,2] [] [] t180801 = true := by
  decide +kernel
def t180800 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180800_ok : checkTreeNode 11 72 12 [6,9,7,1,0,4,10,0,3,2] [11] [] t180800 = true := by
  decide +kernel
def t180799 : CertTree := (.conflictDup 1 3 7 10)
theorem t180799_ok : checkTreeNode 11 72 12 [6,7,9,1,0,4,8,11,3,2] [] [] t180799 = true := by
  decide +kernel
def t180798 : CertTree := (.conflictDup 3 5 5 7)
theorem t180798_ok : checkTreeNode 11 72 12 [6,7,9,1,11,4,8,0,3,2] [] [] t180798 = true := by
  decide +kernel
def t180797 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180797_ok : checkTreeNode 11 72 12 [6,7,9,1,0,4,8,0,3,2] [11] [] t180797 = true := by
  decide +kernel
def t180796 : CertTree := (.conflictDup 1 4 7 10)
theorem t180796_ok : checkTreeNode 11 72 12 [6,7,8,1,0,4,10,11,3,2] [] [] t180796 = true := by
  decide +kernel
def t180795 : CertTree := (.conflictDup 1 3 4 6)
theorem t180795_ok : checkTreeNode 11 72 12 [6,7,8,1,11,4,10,0,3,2] [] [] t180795 = true := by
  decide +kernel
def t180794 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180794_ok : checkTreeNode 11 72 12 [6,7,8,1,0,4,10,0,3,2] [11] [] t180794 = true := by
  decide +kernel
def t147190 : CertTree := (.conflictDup 0 2 7 9)
theorem t147190_ok : checkTreeNode 11 72 11 [7,6,0,1,8,0,4,10,3,2] [] [] t147190 = true := by
  decide +kernel
def t147189 : CertTree := (.branch false t180825 [(2,t180826),(7,t180827)])
theorem t147189_ok : checkTreeNode 11 72 11 [7,6,0,1,8,10,4,0,3,2] [] [] t147189 = true := by
  dsimp only [t147189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180825_ok,t180826_ok,t180827_ok]
  decide +kernel
def t147188 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t147188_ok : checkTreeNode 11 72 11 [7,6,10,1,8,0,4,0,3,2] [] [] t147188 = true := by
  decide +kernel
def t147187 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t147187_ok : checkTreeNode 11 72 11 [7,6,0,1,8,0,4,0,3,2] [10] [] t147187 = true := by
  decide +kernel
def t147186 : CertTree := (.conflictDup 1 4 7 10)
theorem t147186_ok : checkTreeNode 11 72 11 [7,6,8,1,0,0,4,10,3,2] [] [] t147186 = true := by
  decide +kernel
def t147185 : CertTree := (.conflictDup 1 3 5 7)
theorem t147185_ok : checkTreeNode 11 72 11 [7,6,8,1,0,10,4,0,3,2] [] [] t147185 = true := by
  decide +kernel
def t147184 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t147184_ok : checkTreeNode 11 72 11 [7,6,8,1,10,0,4,0,3,2] [] [] t147184 = true := by
  decide +kernel
def t147183 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t147183_ok : checkTreeNode 11 72 11 [7,6,8,1,0,0,4,0,3,2] [10] [] t147183 = true := by
  decide +kernel
def t147182 : CertTree := (.conflictDup 0 2 7 10)
theorem t147182_ok : checkTreeNode 11 72 11 [6,9,0,1,7,0,4,10,3,2] [] [] t147182 = true := by
  decide +kernel
def t147181 : CertTree := (.dual 5001 [(128,p 0x15290714830a41452083c618828c2),(385,p 0x54a41c4a0c34518820c2)] [])
theorem t147181_ok : checkTreeNode 11 72 11 [6,9,0,1,7,10,4,0,3,2] [] [] t147181 = true := by
  decide +kernel
def t147180 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t147180_ok : checkTreeNode 11 72 11 [6,9,10,1,7,0,4,0,3,2] [] [] t147180 = true := by
  decide +kernel
def t147179 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t147179_ok : checkTreeNode 11 72 11 [6,9,0,1,7,0,4,0,3,2] [10] [] t147179 = true := by
  decide +kernel
def t147178 : CertTree := (.conflictDup 0 2 7 10)
theorem t147178_ok : checkTreeNode 11 72 11 [6,9,7,1,0,0,4,10,3,2] [] [] t147178 = true := by
  decide +kernel
def t147177 : CertTree := (.branch false t180822 [(4,t180823),(7,t180824)])
theorem t147177_ok : checkTreeNode 11 72 11 [6,9,7,1,0,10,4,0,3,2] [] [] t147177 = true := by
  dsimp only [t147177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180822_ok,t180823_ok,t180824_ok]
  decide +kernel
def t147176 : CertTree := (.dual 11 [(1,p 0x54a41c78e62873103186),(1,p 0x2a4a0e3c63143188)] [])
theorem t147176_ok : checkTreeNode 11 72 11 [6,9,7,1,10,0,4,0,3,2] [] [] t147176 = true := by
  decide +kernel
def t147175 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t147175_ok : checkTreeNode 11 72 11 [6,9,7,1,0,0,4,0,3,2] [10] [] t147175 = true := by
  decide +kernel
def t147174 : CertTree := (.branch false t180819 [(2,t180820),(7,t180821)])
theorem t147174_ok : checkTreeNode 11 72 11 [6,7,0,1,9,8,4,0,3,2] [] [] t147174 = true := by
  dsimp only [t147174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180819_ok,t180820_ok,t180821_ok]
  decide +kernel
def t147173 : CertTree := (.branch false t180816 [(4,t180817),(7,t180818)])
theorem t147173_ok : checkTreeNode 11 72 11 [6,7,9,1,0,8,4,0,3,2] [] [] t147173 = true := by
  dsimp only [t147173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180816_ok,t180817_ok,t180818_ok]
  decide +kernel
def t147172 : CertTree := (.conflictDup 0 2 7 9)
theorem t147172_ok : checkTreeNode 11 72 11 [6,7,0,1,8,0,4,10,3,2] [] [] t147172 = true := by
  decide +kernel
def t147171 : CertTree := (.branch false t180813 [(2,t180814),(7,t180815)])
theorem t147171_ok : checkTreeNode 11 72 11 [6,7,0,1,8,10,4,0,3,2] [] [] t147171 = true := by
  dsimp only [t147171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180813_ok,t180814_ok,t180815_ok]
  decide +kernel
def t147170 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t147170_ok : checkTreeNode 11 72 11 [6,7,10,1,8,0,4,0,3,2] [] [] t147170 = true := by
  decide +kernel
def t147169 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t147169_ok : checkTreeNode 11 72 11 [6,7,0,1,8,0,4,0,3,2] [10] [] t147169 = true := by
  decide +kernel
def t147168 : CertTree := (.conflictDup 1 3 7 10)
theorem t147168_ok : checkTreeNode 11 72 11 [6,7,8,1,0,0,4,10,3,2] [] [] t147168 = true := by
  decide +kernel
def t147167 : CertTree := (.branch false t180810 [(4,t180811),(7,t180812)])
theorem t147167_ok : checkTreeNode 11 72 11 [6,7,8,1,0,10,4,0,3,2] [] [] t147167 = true := by
  dsimp only [t147167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180810_ok,t180811_ok,t180812_ok]
  decide +kernel
def t147166 : CertTree := (.dual 11 [(1,p 0x54a41c78e62873103186),(1,p 0x2a4a0e3c63143188)] [])
theorem t147166_ok : checkTreeNode 11 72 11 [6,7,8,1,10,0,4,0,3,2] [] [] t147166 = true := by
  decide +kernel
def t147165 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t147165_ok : checkTreeNode 11 72 11 [6,7,8,1,0,0,4,0,3,2] [10] [] t147165 = true := by
  decide +kernel
def t147164 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t147164_ok : checkTreeNode 11 72 11 [7,8,0,1,0,4,10,6,3,2] [] [] t147164 = true := by
  decide +kernel
def t147163 : CertTree := (.conflictDup 3 5 7 10)
theorem t147163_ok : checkTreeNode 11 72 11 [7,8,0,1,10,4,0,6,3,2] [] [] t147163 = true := by
  decide +kernel
def t147162 : CertTree := (.conflictDup 2 4 7 10)
theorem t147162_ok : checkTreeNode 11 72 11 [7,8,10,1,0,4,0,6,3,2] [] [] t147162 = true := by
  decide +kernel
def t147161 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t147161_ok : checkTreeNode 11 72 11 [7,8,0,1,0,4,0,6,3,2] [10] [] t147161 = true := by
  decide +kernel
def t147160 : CertTree := (.conflictDup 1 4 7 10)
theorem t147160_ok : checkTreeNode 11 72 11 [7,6,8,1,0,4,0,10,3,2] [] [] t147160 = true := by
  decide +kernel
def t147159 : CertTree := (.conflictDup 1 3 5 7)
theorem t147159_ok : checkTreeNode 11 72 11 [7,6,8,1,0,4,10,0,3,2] [] [] t147159 = true := by
  decide +kernel
def t147158 : CertTree := (.conflictDup 1 3 4 6)
theorem t147158_ok : checkTreeNode 11 72 11 [7,6,8,1,10,4,0,0,3,2] [] [] t147158 = true := by
  decide +kernel
def t147157 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t147157_ok : checkTreeNode 11 72 11 [7,6,8,1,0,4,0,0,3,2] [10] [] t147157 = true := by
  decide +kernel
def t147156 : CertTree := (.branch false t180806 [(1,t180807),(4,t180808),(6,t180809)])
theorem t147156_ok : checkTreeNode 11 72 11 [6,0,8,1,0,4,0,7,3,2] [] [] t147156 = true := by
  dsimp only [t147156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180806_ok,t180807_ok,t180808_ok,t180809_ok]
  decide +kernel
def t147155 : CertTree := (.conflictDup 5 7 7 10)
theorem t147155_ok : checkTreeNode 11 72 11 [6,0,7,1,0,4,10,9,3,2] [] [] t147155 = true := by
  decide +kernel
def t147154 : CertTree := (.conflictDup 4 6 7 10)
theorem t147154_ok : checkTreeNode 11 72 11 [6,0,7,1,10,4,0,9,3,2] [] [] t147154 = true := by
  decide +kernel
def t147153 : CertTree := (.branch false t180803 [(4,t180804),(6,t180805)])
theorem t147153_ok : checkTreeNode 11 72 11 [6,10,7,1,0,4,0,9,3,2] [] [] t147153 = true := by
  dsimp only [t147153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180803_ok,t180804_ok,t180805_ok]
  decide +kernel
def t147152 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t147152_ok : checkTreeNode 11 72 11 [6,0,7,1,0,4,0,9,3,2] [10] [] t147152 = true := by
  decide +kernel
def t147151 : CertTree := (.conflictDup 0 2 7 10)
theorem t147151_ok : checkTreeNode 11 72 11 [6,9,7,1,0,4,0,10,3,2] [] [] t147151 = true := by
  decide +kernel
def t147150 : CertTree := (.branch false t180800 [(4,t180801),(7,t180802)])
theorem t147150_ok : checkTreeNode 11 72 11 [6,9,7,1,0,4,10,0,3,2] [] [] t147150 = true := by
  dsimp only [t147150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180800_ok,t180801_ok,t180802_ok]
  decide +kernel
def t147149 : CertTree := (.conflictDup 0 2 3 6)
theorem t147149_ok : checkTreeNode 11 72 11 [6,9,7,1,10,4,0,0,3,2] [] [] t147149 = true := by
  decide +kernel
def t147148 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t147148_ok : checkTreeNode 11 72 11 [6,9,7,1,0,4,0,0,3,2] [10] [] t147148 = true := by
  decide +kernel
def t147147 : CertTree := (.branch false t180797 [(4,t180798),(7,t180799)])
theorem t147147_ok : checkTreeNode 11 72 11 [6,7,9,1,0,4,8,0,3,2] [] [] t147147 = true := by
  dsimp only [t147147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180797_ok,t180798_ok,t180799_ok]
  decide +kernel
def t147146 : CertTree := (.conflictDup 1 3 7 10)
theorem t147146_ok : checkTreeNode 11 72 11 [6,7,8,1,0,4,0,10,3,2] [] [] t147146 = true := by
  decide +kernel
def t147145 : CertTree := (.branch false t180794 [(4,t180795),(7,t180796)])
theorem t147145_ok : checkTreeNode 11 72 11 [6,7,8,1,0,4,10,0,3,2] [] [] t147145 = true := by
  dsimp only [t147145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180794_ok,t180795_ok,t180796_ok]
  decide +kernel
def t147144 : CertTree := (.conflictDup 1 3 3 6)
theorem t147144_ok : checkTreeNode 11 72 11 [6,7,8,1,10,4,0,0,3,2] [] [] t147144 = true := by
  decide +kernel
def t147143 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t147143_ok : checkTreeNode 11 72 11 [6,7,8,1,0,4,0,0,3,2] [10] [] t147143 = true := by
  decide +kernel
def t107894 : CertTree := (.branch false t147187 [(2,t147188),(5,t147189),(7,t147190)])
theorem t107894_ok : checkTreeNode 11 72 10 [7,6,0,1,8,0,4,0,3,2] [] [] t107894 = true := by
  dsimp only [t107894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147187_ok,t147188_ok,t147189_ok,t147190_ok]
  decide +kernel
def t107893 : CertTree := (.branch false t147183 [(4,t147184),(5,t147185),(7,t147186)])
theorem t107893_ok : checkTreeNode 11 72 10 [7,6,8,1,0,0,4,0,3,2] [] [] t107893 = true := by
  dsimp only [t107893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147183_ok,t147184_ok,t147185_ok,t147186_ok]
  decide +kernel
def t107892 : CertTree := (.dual 2 [(1,p 0x731848a1082)] [])
theorem t107892_ok : checkTreeNode 11 72 10 [6,0,0,1,7,0,4,9,3,2] [] [] t107892 = true := by
  decide +kernel
def t107891 : CertTree := (.dual 33 [(2,p 0x2a520e29061282894107962882),(1,p 0xa9483884187962882)] [])
theorem t107891_ok : checkTreeNode 11 72 10 [6,0,0,1,7,9,4,0,3,2] [] [] t107891 = true := by
  decide +kernel
def t107890 : CertTree := (.dual 20 [(1,p 0x2a520e4c7314398818c3162082),(1,p 0x2a520e3c7314398818c3162082),(1,p 0x1529071e318a18c4122082)] [])
theorem t107890_ok : checkTreeNode 11 72 10 [6,0,9,1,7,0,4,0,3,2] [] [] t107890 = true := by
  decide +kernel
def t107889 : CertTree := (.branch false t147179 [(2,t147180),(5,t147181),(7,t147182)])
theorem t107889_ok : checkTreeNode 11 72 10 [6,9,0,1,7,0,4,0,3,2] [] [] t107889 = true := by
  dsimp only [t107889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147179_ok,t147180_ok,t147181_ok,t147182_ok]
  decide +kernel
def t107888 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t107888_ok : checkTreeNode 11 72 10 [6,0,0,1,7,0,4,0,3,2] [9] [] t107888 = true := by
  decide +kernel
def t107887 : CertTree := (.dual 10004 [(556,p 0xa9e394818a3122082),(1111,p 0x79a314814a3122082)] [])
theorem t107887_ok : checkTreeNode 11 72 10 [6,0,7,1,0,0,4,9,3,2] [] [] t107887 = true := by
  decide +kernel
def t107886 : CertTree := (.dual 16 [(1,p 0x2a520e29061e39481ca3162082),(1,p 0x2a520e21061e314814a3122082)] [])
theorem t107886_ok : checkTreeNode 11 72 10 [6,0,7,1,0,9,4,0,3,2] [] [] t107886 = true := by
  decide +kernel
def t107885 : CertTree := (.dual 20 [(1,p 0x2a520e4c7314398818c3162082),(1,p 0x2a520e3c7314398818c3162082),(1,p 0x1529071e318a18c4122082)] [])
theorem t107885_ok : checkTreeNode 11 72 10 [6,0,7,1,9,0,4,0,3,2] [] [] t107885 = true := by
  decide +kernel
def t107884 : CertTree := (.branch false t147175 [(4,t147176),(5,t147177),(7,t147178)])
theorem t107884_ok : checkTreeNode 11 72 10 [6,9,7,1,0,0,4,0,3,2] [] [] t107884 = true := by
  dsimp only [t107884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147175_ok,t147176_ok,t147177_ok,t147178_ok]
  decide +kernel
def t107883 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t107883_ok : checkTreeNode 11 72 10 [6,0,7,1,0,0,4,0,3,2] [9] [] t107883 = true := by
  decide +kernel
def t107882 : CertTree := (.conflictDup 5 7 7 9)
theorem t107882_ok : checkTreeNode 11 72 10 [6,7,0,1,0,8,4,9,3,2] [] [] t107882 = true := by
  decide +kernel
def t107881 : CertTree := (.advance 3 5 t147174)
theorem t107881_ok : checkTreeNode 11 72 10 [6,7,0,1,9,8,4,0,3,2] [] [] t107881 = true := by
  dsimp only [t107881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147174_ok]
  decide +kernel
def t107880 : CertTree := (.advance 2 4 t147173)
theorem t107880_ok : checkTreeNode 11 72 10 [6,7,9,1,0,8,4,0,3,2] [] [] t107880 = true := by
  dsimp only [t107880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147173_ok]
  decide +kernel
def t107879 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107879_ok : checkTreeNode 11 72 10 [6,7,0,1,0,8,4,0,3,2] [9] [] t107879 = true := by
  decide +kernel
def t107878 : CertTree := (.branch false t147169 [(2,t147170),(5,t147171),(7,t147172)])
theorem t107878_ok : checkTreeNode 11 72 10 [6,7,0,1,8,0,4,0,3,2] [] [] t107878 = true := by
  dsimp only [t107878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147169_ok,t147170_ok,t147171_ok,t147172_ok]
  decide +kernel
def t107877 : CertTree := (.branch false t147165 [(4,t147166),(5,t147167),(7,t147168)])
theorem t107877_ok : checkTreeNode 11 72 10 [6,7,8,1,0,0,4,0,3,2] [] [] t107877 = true := by
  dsimp only [t107877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147165_ok,t147166_ok,t147167_ok,t147168_ok]
  decide +kernel
def t107876 : CertTree := (.branch false t147161 [(2,t147162),(4,t147163),(6,t147164)])
theorem t107876_ok : checkTreeNode 11 72 10 [7,8,0,1,0,4,0,6,3,2] [] [] t107876 = true := by
  dsimp only [t107876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147161_ok,t147162_ok,t147163_ok,t147164_ok]
  decide +kernel
def t107875 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107875_ok : checkTreeNode 11 72 10 [8,6,0,1,0,4,9,7,3,2] [] [] t107875 = true := by
  decide +kernel
def t107874 : CertTree := (.conflictDup 3 5 7 9)
theorem t107874_ok : checkTreeNode 11 72 10 [8,6,0,1,9,4,0,7,3,2] [] [] t107874 = true := by
  decide +kernel
def t107873 : CertTree := (.conflictDup 2 4 7 9)
theorem t107873_ok : checkTreeNode 11 72 10 [8,6,9,1,0,4,0,7,3,2] [] [] t107873 = true := by
  decide +kernel
def t107872 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107872_ok : checkTreeNode 11 72 10 [8,6,0,1,0,4,0,7,3,2] [9] [] t107872 = true := by
  decide +kernel
def t107871 : CertTree := (.branch false t147157 [(4,t147158),(6,t147159),(7,t147160)])
theorem t107871_ok : checkTreeNode 11 72 10 [7,6,8,1,0,4,0,0,3,2] [] [] t107871 = true := by
  dsimp only [t107871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147157_ok,t147158_ok,t147159_ok,t147160_ok]
  decide +kernel
def t107870 : CertTree := (.advance 7 9 t147156)
theorem t107870_ok : checkTreeNode 11 72 10 [6,0,8,1,0,4,0,7,3,2] [] [] t107870 = true := by
  dsimp only [t107870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147156_ok]
  decide +kernel
def t107869 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107869_ok : checkTreeNode 11 72 10 [6,8,0,1,0,4,9,7,3,2] [] [] t107869 = true := by
  decide +kernel
def t107868 : CertTree := (.conflictDup 3 5 7 9)
theorem t107868_ok : checkTreeNode 11 72 10 [6,8,0,1,9,4,0,7,3,2] [] [] t107868 = true := by
  decide +kernel
def t107867 : CertTree := (.conflictDup 2 4 7 9)
theorem t107867_ok : checkTreeNode 11 72 10 [6,8,9,1,0,4,0,7,3,2] [] [] t107867 = true := by
  decide +kernel
def t107866 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107866_ok : checkTreeNode 11 72 10 [6,8,0,1,0,4,0,7,3,2] [9] [] t107866 = true := by
  decide +kernel
def t107865 : CertTree := (.branch false t147152 [(1,t147153),(4,t147154),(6,t147155)])
theorem t107865_ok : checkTreeNode 11 72 10 [6,0,7,1,0,4,0,9,3,2] [] [] t107865 = true := by
  dsimp only [t107865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147152_ok,t147153_ok,t147154_ok,t147155_ok]
  decide +kernel
def t107864 : CertTree := (.dual 9999 [(222,p 0x2a520e29061e39481ca31a3082),(889,p 0x2a520e29061e394818a3122082)] [])
theorem t107864_ok : checkTreeNode 11 72 10 [6,0,7,1,0,4,9,0,3,2] [] [] t107864 = true := by
  decide +kernel
def t107863 : CertTree := (.dual 9 [(1,p 0x1554739839ca1ce4162082),(1,p 0x54f1ce60a1082)] [])
theorem t107863_ok : checkTreeNode 11 72 10 [6,0,7,1,9,4,0,0,3,2] [] [] t107863 = true := by
  decide +kernel
def t107862 : CertTree := (.branch false t147148 [(4,t147149),(6,t147150),(7,t147151)])
theorem t107862_ok : checkTreeNode 11 72 10 [6,9,7,1,0,4,0,0,3,2] [] [] t107862 = true := by
  dsimp only [t107862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147148_ok,t147149_ok,t147150_ok,t147151_ok]
  decide +kernel
def t107861 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107861_ok : checkTreeNode 11 72 10 [6,0,7,1,0,4,0,0,3,2] [9] [] t107861 = true := by
  decide +kernel
def t107860 : CertTree := (.conflictDup 5 7 7 9)
theorem t107860_ok : checkTreeNode 11 72 10 [6,7,0,1,0,4,8,9,3,2] [] [] t107860 = true := by
  decide +kernel
def t107859 : CertTree := (.conflictDup 0 2 4 6)
theorem t107859_ok : checkTreeNode 11 72 10 [6,7,0,1,9,4,8,0,3,2] [] [] t107859 = true := by
  decide +kernel
def t107858 : CertTree := (.advance 2 4 t147147)
theorem t107858_ok : checkTreeNode 11 72 10 [6,7,9,1,0,4,8,0,3,2] [] [] t107858 = true := by
  dsimp only [t107858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147147_ok]
  decide +kernel
def t107857 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107857_ok : checkTreeNode 11 72 10 [6,7,0,1,0,4,8,0,3,2] [9] [] t107857 = true := by
  decide +kernel
def t107856 : CertTree := (.branch false t147143 [(4,t147144),(6,t147145),(7,t147146)])
theorem t107856_ok : checkTreeNode 11 72 10 [6,7,8,1,0,4,0,0,3,2] [] [] t107856 = true := by
  dsimp only [t107856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147143_ok,t147144_ok,t147145_ok,t147146_ok]
  decide +kernel
def t68452 : CertTree := (.conflictDup 0 2 7 10)
theorem t68452_ok : checkTreeNode 11 72 9 [7,6,0,1,0,0,4,8,3,2] [] [] t68452 = true := by
  decide +kernel
def t68451 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t68451_ok : checkTreeNode 11 72 9 [7,6,0,1,0,8,4,0,3,2] [] [] t68451 = true := by
  decide +kernel
def t68450 : CertTree := (.advance 3 5 t107894)
theorem t68450_ok : checkTreeNode 11 72 9 [7,6,0,1,8,0,4,0,3,2] [] [] t68450 = true := by
  dsimp only [t68450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107894_ok]
  decide +kernel
def t68449 : CertTree := (.advance 2 4 t107893)
theorem t68449_ok : checkTreeNode 11 72 9 [7,6,8,1,0,0,4,0,3,2] [] [] t68449 = true := by
  dsimp only [t68449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107893_ok]
  decide +kernel
def t68448 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t68448_ok : checkTreeNode 11 72 9 [7,6,0,1,0,0,4,0,3,2] [8] [] t68448 = true := by
  decide +kernel
def t68447 : CertTree := (.branch false t107888 [(1,t107889),(2,t107890),(5,t107891),(7,t107892)])
theorem t68447_ok : checkTreeNode 11 72 9 [6,0,0,1,7,0,4,0,3,2] [] [] t68447 = true := by
  dsimp only [t68447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107888_ok,t107889_ok,t107890_ok,t107891_ok,t107892_ok]
  decide +kernel
def t68446 : CertTree := (.branch false t107883 [(1,t107884),(4,t107885),(5,t107886),(7,t107887)])
theorem t68446_ok : checkTreeNode 11 72 9 [6,0,7,1,0,0,4,0,3,2] [] [] t68446 = true := by
  dsimp only [t68446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107883_ok,t107884_ok,t107885_ok,t107886_ok,t107887_ok]
  decide +kernel
def t68445 : CertTree := (.conflictDup 0 2 7 10)
theorem t68445_ok : checkTreeNode 11 72 9 [6,7,0,1,0,0,4,8,3,2] [] [] t68445 = true := by
  decide +kernel
def t68444 : CertTree := (.branch false t107879 [(2,t107880),(4,t107881),(7,t107882)])
theorem t68444_ok : checkTreeNode 11 72 9 [6,7,0,1,0,8,4,0,3,2] [] [] t68444 = true := by
  dsimp only [t68444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107879_ok,t107880_ok,t107881_ok,t107882_ok]
  decide +kernel
def t68443 : CertTree := (.advance 3 5 t107878)
theorem t68443_ok : checkTreeNode 11 72 9 [6,7,0,1,8,0,4,0,3,2] [] [] t68443 = true := by
  dsimp only [t68443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107878_ok]
  decide +kernel
def t68442 : CertTree := (.advance 2 4 t107877)
theorem t68442_ok : checkTreeNode 11 72 9 [6,7,8,1,0,0,4,0,3,2] [] [] t68442 = true := by
  dsimp only [t68442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107877_ok]
  decide +kernel
def t68441 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t68441_ok : checkTreeNode 11 72 9 [6,7,0,1,0,0,4,0,3,2] [8] [] t68441 = true := by
  decide +kernel
def t68440 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t68440_ok : checkTreeNode 11 72 9 [7,0,0,1,0,4,8,6,3,2] [] [] t68440 = true := by
  decide +kernel
def t68439 : CertTree := (.conflictDup 3 5 7 9)
theorem t68439_ok : checkTreeNode 11 72 9 [7,0,0,1,8,4,0,6,3,2] [] [] t68439 = true := by
  decide +kernel
def t68438 : CertTree := (.conflictDup 2 4 7 9)
theorem t68438_ok : checkTreeNode 11 72 9 [7,0,8,1,0,4,0,6,3,2] [] [] t68438 = true := by
  decide +kernel
def t68437 : CertTree := (.advance 7 9 t107876)
theorem t68437_ok : checkTreeNode 11 72 9 [7,8,0,1,0,4,0,6,3,2] [] [] t68437 = true := by
  dsimp only [t68437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107876_ok]
  decide +kernel
def t68436 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68436_ok : checkTreeNode 11 72 9 [7,0,0,1,0,4,0,6,3,2] [8] [] t68436 = true := by
  decide +kernel
def t68435 : CertTree := (.conflictDup 5 7 7 10)
theorem t68435_ok : checkTreeNode 11 72 9 [0,6,0,1,0,4,8,7,3,2] [] [] t68435 = true := by
  decide +kernel
def t68434 : CertTree := (.conflictDup 4 6 7 10)
theorem t68434_ok : checkTreeNode 11 72 9 [0,6,0,1,8,4,0,7,3,2] [] [] t68434 = true := by
  decide +kernel
def t68433 : CertTree := (.dual 30 [(1,p 0x1528e622394818a30a510b),(2,p 0xa90730f18a40a5189),(2,p 0x3c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68433_ok : checkTreeNode 11 72 9 [0,6,8,1,0,4,0,7,3,2] [] [] t68433 = true := by
  decide +kernel
def t68432 : CertTree := (.branch false t107872 [(2,t107873),(4,t107874),(6,t107875)])
theorem t68432_ok : checkTreeNode 11 72 9 [8,6,0,1,0,4,0,7,3,2] [] [] t68432 = true := by
  dsimp only [t68432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107872_ok,t107873_ok,t107874_ok,t107875_ok]
  decide +kernel
def t68431 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68431_ok : checkTreeNode 11 72 9 [0,6,0,1,0,4,0,7,3,2] [8] [] t68431 = true := by
  decide +kernel
def t68430 : CertTree := (.conflictDup 0 2 7 10)
theorem t68430_ok : checkTreeNode 11 72 9 [7,6,0,1,0,4,0,8,3,2] [] [] t68430 = true := by
  decide +kernel
def t68429 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t68429_ok : checkTreeNode 11 72 9 [7,6,0,1,0,4,8,0,3,2] [] [] t68429 = true := by
  decide +kernel
def t68428 : CertTree := (.conflictDup 0 2 3 6)
theorem t68428_ok : checkTreeNode 11 72 9 [7,6,0,1,8,4,0,0,3,2] [] [] t68428 = true := by
  decide +kernel
def t68427 : CertTree := (.advance 2 4 t107871)
theorem t68427_ok : checkTreeNode 11 72 9 [7,6,8,1,0,4,0,0,3,2] [] [] t68427 = true := by
  dsimp only [t68427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107871_ok]
  decide +kernel
def t68426 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68426_ok : checkTreeNode 11 72 9 [7,6,0,1,0,4,0,0,3,2] [8] [] t68426 = true := by
  decide +kernel
def t68425 : CertTree := (.conflictDup 5 7 7 10)
theorem t68425_ok : checkTreeNode 11 72 9 [6,0,0,1,0,4,8,7,3,2] [] [] t68425 = true := by
  decide +kernel
def t68424 : CertTree := (.conflictDup 4 6 7 10)
theorem t68424_ok : checkTreeNode 11 72 9 [6,0,0,1,8,4,0,7,3,2] [] [] t68424 = true := by
  decide +kernel
def t68423 : CertTree := (.advance 2 4 t107870)
theorem t68423_ok : checkTreeNode 11 72 9 [6,0,8,1,0,4,0,7,3,2] [] [] t68423 = true := by
  dsimp only [t68423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107870_ok]
  decide +kernel
def t68422 : CertTree := (.branch false t107866 [(2,t107867),(4,t107868),(6,t107869)])
theorem t68422_ok : checkTreeNode 11 72 9 [6,8,0,1,0,4,0,7,3,2] [] [] t68422 = true := by
  dsimp only [t68422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107866_ok,t107867_ok,t107868_ok,t107869_ok]
  decide +kernel
def t68421 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68421_ok : checkTreeNode 11 72 9 [6,0,0,1,0,4,0,7,3,2] [8] [] t68421 = true := by
  decide +kernel
def t68420 : CertTree := (.branch false t107861 [(1,t107862),(4,t107863),(6,t107864),(7,t107865)])
theorem t68420_ok : checkTreeNode 11 72 9 [6,0,7,1,0,4,0,0,3,2] [] [] t68420 = true := by
  dsimp only [t68420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107861_ok,t107862_ok,t107863_ok,t107864_ok,t107865_ok]
  decide +kernel
def t68419 : CertTree := (.conflictDup 0 2 7 10)
theorem t68419_ok : checkTreeNode 11 72 9 [6,7,0,1,0,4,0,8,3,2] [] [] t68419 = true := by
  decide +kernel
def t68418 : CertTree := (.branch false t107857 [(2,t107858),(4,t107859),(7,t107860)])
theorem t68418_ok : checkTreeNode 11 72 9 [6,7,0,1,0,4,8,0,3,2] [] [] t68418 = true := by
  dsimp only [t68418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107857_ok,t107858_ok,t107859_ok,t107860_ok]
  decide +kernel
def t68417 : CertTree := (.conflictDup 0 2 3 6)
theorem t68417_ok : checkTreeNode 11 72 9 [6,7,0,1,8,4,0,0,3,2] [] [] t68417 = true := by
  decide +kernel
def t68416 : CertTree := (.advance 2 4 t107856)
theorem t68416_ok : checkTreeNode 11 72 9 [6,7,8,1,0,4,0,0,3,2] [] [] t68416 = true := by
  dsimp only [t68416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107856_ok]
  decide +kernel
def t68415 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68415_ok : checkTreeNode 11 72 9 [6,7,0,1,0,4,0,0,3,2] [8] [] t68415 = true := by
  decide +kernel
def t36829 : CertTree := (.dual 2 [(1,p 0x3cb14a4083185)] [])
theorem t36829_ok : checkTreeNode 11 72 8 [0,6,0,1,0,0,4,7,3,2] [] [] t36829 = true := by
  decide +kernel
def t36828 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c729058a3109)] [])
theorem t36828_ok : checkTreeNode 11 72 8 [0,6,0,1,0,7,4,0,3,2] [] [] t36828 = true := by
  decide +kernel
def t36827 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t36827_ok : checkTreeNode 11 72 8 [0,6,0,1,7,0,4,0,3,2] [] [] t36827 = true := by
  decide +kernel
def t36826 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a30a5109),(666,p 0x2a520e44f1ca40a5189),(4667,p 0x3)] [])
theorem t36826_ok : checkTreeNode 11 72 8 [0,6,7,1,0,0,4,0,3,2] [] [] t36826 = true := by
  decide +kernel
def t36825 : CertTree := (.branch false t68448 [(2,t68449),(4,t68450),(5,t68451),(7,t68452)])
theorem t36825_ok : checkTreeNode 11 72 8 [7,6,0,1,0,0,4,0,3,2] [] [] t36825 = true := by
  dsimp only [t36825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68448_ok,t68449_ok,t68450_ok,t68451_ok,t68452_ok]
  decide +kernel
def t36824 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t36824_ok : checkTreeNode 11 72 8 [0,6,0,1,0,0,4,0,3,2] [7] [] t36824 = true := by
  decide +kernel
def t36823 : CertTree := (.dual 9999 [(769,p 0x153c72905922082),(2308,p 0xd2c529048a1082),(769,p 0x63181084)] [])
theorem t36823_ok : checkTreeNode 11 72 8 [6,0,0,1,0,0,4,7,3,2] [] [] t36823 = true := by
  decide +kernel
def t36822 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72906962082)] [])
theorem t36822_ok : checkTreeNode 11 72 8 [6,0,0,1,0,7,4,0,3,2] [] [] t36822 = true := by
  decide +kernel
def t36821 : CertTree := (.advance 3 5 t68447)
theorem t36821_ok : checkTreeNode 11 72 8 [6,0,0,1,7,0,4,0,3,2] [] [] t36821 = true := by
  dsimp only [t36821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68447_ok]
  decide +kernel
def t36820 : CertTree := (.advance 2 4 t68446)
theorem t36820_ok : checkTreeNode 11 72 8 [6,0,7,1,0,0,4,0,3,2] [] [] t36820 = true := by
  dsimp only [t36820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68446_ok]
  decide +kernel
def t36819 : CertTree := (.branch false t68441 [(2,t68442),(4,t68443),(5,t68444),(7,t68445)])
theorem t36819_ok : checkTreeNode 11 72 8 [6,7,0,1,0,0,4,0,3,2] [] [] t36819 = true := by
  dsimp only [t36819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68441_ok,t68442_ok,t68443_ok,t68444_ok,t68445_ok]
  decide +kernel
def t36818 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36818_ok : checkTreeNode 11 72 8 [6,0,0,1,0,0,4,0,3,2] [7] [] t36818 = true := by
  decide +kernel
def t36817 : CertTree := (.conflictDup 5 7 7 10)
theorem t36817_ok : checkTreeNode 11 72 8 [0,0,0,1,0,4,7,6,3,2] [] [] t36817 = true := by
  decide +kernel
def t36816 : CertTree := (.conflictDup 4 6 7 10)
theorem t36816_ok : checkTreeNode 11 72 8 [0,0,0,1,7,4,0,6,3,2] [] [] t36816 = true := by
  decide +kernel
def t36815 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c9290314634b),(310,p 0x2a49cc3c62902946249),(620,p 0x2a49cc3462902946249),(310,p 0x2a41cc3462902946249),(232,p 0x1ce71a3148145),(698,p 0x162948145),(1861,p 0x3)] [])
theorem t36815_ok : checkTreeNode 11 72 8 [0,0,7,1,0,4,0,6,3,2] [] [] t36815 = true := by
  decide +kernel
def t36814 : CertTree := (.dual 13 [(1,p 0x2a51cc3c729068a3109),(1,p 0x2239cc3462904883105)] [])
theorem t36814_ok : checkTreeNode 11 72 8 [0,7,0,1,0,4,0,6,3,2] [] [] t36814 = true := by
  decide +kernel
def t36813 : CertTree := (.branch false t68436 [(1,t68437),(2,t68438),(4,t68439),(6,t68440)])
theorem t36813_ok : checkTreeNode 11 72 8 [7,0,0,1,0,4,0,6,3,2] [] [] t36813 = true := by
  dsimp only [t36813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68436_ok,t68437_ok,t68438_ok,t68439_ok,t68440_ok]
  decide +kernel
def t36812 : CertTree := (.dual 30 [(1,p 0x54a39888e520d2cb),(2,p 0x54839878c520b249),(2,p 0x3c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t36812_ok : checkTreeNode 11 72 8 [0,0,0,1,0,4,0,6,3,2] [7] [] t36812 = true := by
  decide +kernel
def t36811 : CertTree := (.branch false t68431 [(0,t68432),(2,t68433),(4,t68434),(6,t68435)])
theorem t36811_ok : checkTreeNode 11 72 8 [0,6,0,1,0,4,0,7,3,2] [] [] t36811 = true := by
  dsimp only [t36811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68431_ok,t68432_ok,t68433_ok,t68434_ok,t68435_ok]
  decide +kernel
def t36810 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c729058a3109)] [])
theorem t36810_ok : checkTreeNode 11 72 8 [0,6,0,1,0,4,7,0,3,2] [] [] t36810 = true := by
  decide +kernel
def t36809 : CertTree := (.dual 10000 [(476,p 0x55528e614728a39078c310d),(953,p 0x153c73984883105),(5238,p 0x3)] [])
theorem t36809_ok : checkTreeNode 11 72 8 [0,6,0,1,7,4,0,0,3,2] [] [] t36809 = true := by
  decide +kernel
def t36808 : CertTree := (.dual 9999 [(833,p 0x55524e61e314818a30a5109),(417,p 0x2a990730d18a40c5189),(208,p 0x2a88e730d14a40a5189),(625,p 0xe7383),(3542,p 0x3)] [])
theorem t36808_ok : checkTreeNode 11 72 8 [0,6,7,1,0,4,0,0,3,2] [] [] t36808 = true := by
  decide +kernel
def t36807 : CertTree := (.branch false t68426 [(2,t68427),(4,t68428),(6,t68429),(7,t68430)])
theorem t36807_ok : checkTreeNode 11 72 8 [7,6,0,1,0,4,0,0,3,2] [] [] t36807 = true := by
  dsimp only [t36807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68426_ok,t68427_ok,t68428_ok,t68429_ok,t68430_ok]
  decide +kernel
def t36806 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36806_ok : checkTreeNode 11 72 8 [0,6,0,1,0,4,0,0,3,2] [7] [] t36806 = true := by
  decide +kernel
def t36805 : CertTree := (.branch false t68421 [(1,t68422),(2,t68423),(4,t68424),(6,t68425)])
theorem t36805_ok : checkTreeNode 11 72 8 [6,0,0,1,0,4,0,7,3,2] [] [] t36805 = true := by
  dsimp only [t36805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68421_ok,t68422_ok,t68423_ok,t68424_ok,t68425_ok]
  decide +kernel
def t36804 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72906962082)] [])
theorem t36804_ok : checkTreeNode 11 72 8 [6,0,0,1,0,4,7,0,3,2] [] [] t36804 = true := by
  decide +kernel
def t36803 : CertTree := (.dual 9999 [(357,p 0x55528e614728a39079a3082),(714,p 0x153c739848a1082),(1965,p 0x44739c48a1082),(535,p 0x111ce70a1082)] [])
theorem t36803_ok : checkTreeNode 11 72 8 [6,0,0,1,7,4,0,0,3,2] [] [] t36803 = true := by
  decide +kernel
def t36802 : CertTree := (.advance 2 4 t68420)
theorem t36802_ok : checkTreeNode 11 72 8 [6,0,7,1,0,4,0,0,3,2] [] [] t36802 = true := by
  dsimp only [t36802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68420_ok]
  decide +kernel
def t36801 : CertTree := (.branch false t68415 [(2,t68416),(4,t68417),(6,t68418),(7,t68419)])
theorem t36801_ok : checkTreeNode 11 72 8 [6,7,0,1,0,4,0,0,3,2] [] [] t36801 = true := by
  dsimp only [t36801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68415_ok,t68416_ok,t68417_ok,t68418_ok,t68419_ok]
  decide +kernel
def t36800 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36800_ok : checkTreeNode 11 72 8 [6,0,0,1,0,4,0,0,3,2] [7] [] t36800 = true := by
  decide +kernel
def t17157 : CertTree := (.dual 10004 [(78,p 0x2a992520d34b),(310,p 0x2678c520b249),(620,p 0x2668c520b249),(310,p 0x2268c520b249),(232,p 0x1a68c5209145),(698,p 0x6962948145),(1861,p 0x3)] [])
theorem t17157_ok : checkTreeNode 11 72 7 [0,0,0,1,0,0,4,6,3,2] [] [] t17157 = true := by
  decide +kernel
def t17156 : CertTree := (.dual 10001 [(556,p 0xa94838a41878e520f349),(555,p 0xa94838a41878e520b249),(2222,p 0x143)] [])
theorem t17156_ok : checkTreeNode 11 72 7 [0,0,0,1,0,6,4,0,3,2] [] [] t17156 = true := by
  decide +kernel
def t17155 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e620b2c9),(666,p 0xa9483911cc50e620b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t17155_ok : checkTreeNode 11 72 7 [0,0,0,1,6,0,4,0,3,2] [] [] t17155 = true := by
  decide +kernel
def t17154 : CertTree := (.dual 9999 [(667,p 0xa9483933c729029462c9),(666,p 0xa9483913c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t17154_ok : checkTreeNode 11 72 7 [0,0,6,1,0,0,4,0,3,2] [] [] t17154 = true := by
  decide +kernel
def t17153 : CertTree := (.branch false t36824 [(0,t36825),(2,t36826),(4,t36827),(5,t36828),(7,t36829)])
theorem t17153_ok : checkTreeNode 11 72 7 [0,6,0,1,0,0,4,0,3,2] [] [] t17153 = true := by
  dsimp only [t17153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36824_ok,t36825_ok,t36826_ok,t36827_ok,t36828_ok,t36829_ok]
  decide +kernel
def t17152 : CertTree := (.branch false t36818 [(1,t36819),(2,t36820),(4,t36821),(5,t36822),(7,t36823)])
theorem t17152_ok : checkTreeNode 11 72 7 [6,0,0,1,0,0,4,0,3,2] [] [] t17152 = true := by
  dsimp only [t17152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36818_ok,t36819_ok,t36820_ok,t36821_ok,t36822_ok,t36823_ok]
  decide +kernel
def t17151 : CertTree := (.dual 30 [(1,p 0x1529072a88e520d2cb),(2,p 0x1529072278c520b249),(2,p 0x29081e68a52071c7),(1,p 0x1a294a145),(9,p 0x3)] [])
theorem t17151_ok : checkTreeNode 11 72 7 [0,0,0,1,0,0,4,0,3,2] [6] [] t17151 = true := by
  decide +kernel
def t17150 : CertTree := (.branch false t36812 [(0,t36813),(1,t36814),(2,t36815),(4,t36816),(6,t36817)])
theorem t17150_ok : checkTreeNode 11 72 7 [0,0,0,1,0,4,0,6,3,2] [] [] t17150 = true := by
  dsimp only [t17150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36812_ok,t36813_ok,t36814_ok,t36815_ok,t36816_ok,t36817_ok]
  decide +kernel
def t17149 : CertTree := (.dual 10001 [(556,p 0xa94838a41878e520f349),(555,p 0xa94838a41878e520b249),(2222,p 0x143)] [])
theorem t17149_ok : checkTreeNode 11 72 7 [0,0,0,1,0,4,6,0,3,2] [] [] t17149 = true := by
  decide +kernel
def t17148 : CertTree := (.dual 50 [(2,p 0xaaa51cc24e512720d34b),(1,p 0xaaa41cc1ce50e720d2cb),(2,p 0xaaa39cc1ce50e720b2cb),(5,p 0x4210143),(3,p 0x143),(17,p 0x3)] [])
theorem t17148_ok : checkTreeNode 11 72 7 [0,0,0,1,6,4,0,0,3,2] [] [] t17148 = true := by
  decide +kernel
def t17147 : CertTree := (.dual 9999 [(833,p 0xaaa49cc3c629031462c9),(417,p 0xaa641cc3462903146249),(208,p 0xaa239cc3452902946249),(209,p 0x39ce1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t17147_ok : checkTreeNode 11 72 7 [0,0,6,1,0,4,0,0,3,2] [] [] t17147 = true := by
  decide +kernel
def t17146 : CertTree := (.branch false t36806 [(0,t36807),(2,t36808),(4,t36809),(6,t36810),(7,t36811)])
theorem t17146_ok : checkTreeNode 11 72 7 [0,6,0,1,0,4,0,0,3,2] [] [] t17146 = true := by
  dsimp only [t17146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36806_ok,t36807_ok,t36808_ok,t36809_ok,t36810_ok,t36811_ok]
  decide +kernel
def t17145 : CertTree := (.branch false t36800 [(1,t36801),(2,t36802),(4,t36803),(6,t36804),(7,t36805)])
theorem t17145_ok : checkTreeNode 11 72 7 [6,0,0,1,0,4,0,0,3,2] [] [] t17145 = true := by
  dsimp only [t17145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36800_ok,t36801_ok,t36802_ok,t36803_ok,t36804_ok,t36805_ok]
  decide +kernel
def t17144 : CertTree := (.dual 30 [(1,p 0x1554a39888e520d2cb),(2,p 0x1554839878c520b249),(2,p 0x153c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t17144_ok : checkTreeNode 11 72 7 [0,0,0,1,0,4,0,0,3,2] [6] [] t17144 = true := by
  decide +kernel
def t6061 : CertTree := (.branch false t17151 [(0,t17152),(1,t17153),(2,t17154),(4,t17155),(5,t17156),(7,t17157)])
theorem t6061_ok : checkTreeNode 11 72 6 [0,0,0,1,0,0,4,0,3,2] [] [] t6061 = true := by
  dsimp only [t6061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17151_ok,t17152_ok,t17153_ok,t17154_ok,t17155_ok,t17156_ok,t17157_ok]
  decide +kernel
def t6060 : CertTree := (.branch false t17144 [(0,t17145),(1,t17146),(2,t17147),(4,t17148),(6,t17149),(7,t17150)])
theorem t6060_ok : checkTreeNode 11 72 6 [0,0,0,1,0,4,0,0,3,2] [] [] t6060 = true := by
  dsimp only [t6060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17144_ok,t17145_ok,t17146_ok,t17147_ok,t17148_ok,t17149_ok,t17150_ok]
  decide +kernel
def t1686 : CertTree := (.conflictDup 0 2 4 6)
theorem t1686_ok : checkTreeNode 11 72 5 [2,3,0,0,1,4,0,0,0,0] [] [] t1686 = true := by
  decide +kernel
def t1685 : CertTree := (.conflictDup 0 2 3 5)
theorem t1685_ok : checkTreeNode 11 72 5 [2,3,0,4,1,0,0,0,0,0] [] [] t1685 = true := by
  decide +kernel
def t1684 : CertTree := (.dual 10 [(1,p 0x5555533c731468c41852082902),(4,p 0xaa689e318c),(1,p 0x5494a439ce),(2,p 0x5294)] [])
theorem t1684_ok : checkTreeNode 11 72 5 [2,3,4,0,1,0,0,0,0,0] [] [] t1684 = true := by
  decide +kernel
def t1683 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f34518828c2),(2,p 0xaaaaaa88e628d2c418820c2),(2,p 0xaaaa9e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t1683_ok : checkTreeNode 11 72 5 [2,3,0,0,1,0,0,0,0,0] [4] [] t1683 = true := by
  decide +kernel
def t1682 : CertTree := (.dual 40 [(1,p 0xaa668c520d249),(2,p 0xaa268c520b245),(1,p 0x89a68c5209145),(9,p 0x89a58a5209145),(1,p 0x79a58a5209145),(4,p 0x318c143),(6,p 0xc6303)] [])
theorem t1682_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,0,4,3,2] [] [] t1682 = true := by
  decide +kernel
def t1681 : CertTree := (.advance 8 10 t6061)
theorem t1681_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,4,0,3,2] [] [] t1681 = true := by
  dsimp only [t1681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6061_ok]
  decide +kernel
def t1680 : CertTree := (.advance 8 10 t6060)
theorem t1680_ok : checkTreeNode 11 72 5 [0,0,0,1,0,4,0,0,3,2] [] [] t1680 = true := by
  dsimp only [t1680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6060_ok]
  decide +kernel
end Pure11L72
