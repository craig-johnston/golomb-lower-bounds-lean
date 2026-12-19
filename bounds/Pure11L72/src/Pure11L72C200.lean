import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227641 : CertTree := (.conflictDup 1 3 6 9)
theorem t227641_ok : checkTreeNode 11 72 16 [5,1,15,8,9,10,2,11,3,4] [] [] t227641 = true := by
  decide +kernel
def t227640 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227640_ok : checkTreeNode 11 72 16 [5,1,0,8,9,10,2,11,3,4] [15] [] t227640 = true := by
  decide +kernel
def t227639 : CertTree := (.conflictDup 3 5 7 10)
theorem t227639_ok : checkTreeNode 11 72 16 [5,1,8,10,12,11,2,15,3,4] [] [] t227639 = true := by
  decide +kernel
def t227638 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227638_ok : checkTreeNode 11 72 16 [5,1,8,10,12,11,2,0,3,4] [15] [] t227638 = true := by
  decide +kernel
def t224226 : CertTree := (.conflictDup 4 6 7 9)
theorem t224226_ok : checkTreeNode 11 72 15 [5,1,12,11,9,8,2,14,3,4] [] [] t224226 = true := by
  decide +kernel
def t224225 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224225_ok : checkTreeNode 11 72 15 [5,1,12,11,9,8,2,0,3,4] [14] [] t224225 = true := by
  decide +kernel
def t224224 : CertTree := (.branch false t227640 [(2,t227641)])
theorem t224224_ok : checkTreeNode 11 72 15 [5,1,0,8,9,10,2,11,3,4] [] [] t224224 = true := by
  dsimp only [t224224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227640_ok,t227641_ok]
  decide +kernel
def t224223 : CertTree := (.branch false t227638 [(7,t227639)])
theorem t224223_ok : checkTreeNode 11 72 15 [5,1,8,10,12,11,2,0,3,4] [] [] t224223 = true := by
  dsimp only [t224223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227638_ok,t227639_ok]
  decide +kernel
def t216277 : CertTree := (.branch false t224225 [(7,t224226)])
theorem t216277_ok : checkTreeNode 11 72 14 [5,1,12,11,9,8,2,0,3,4] [] [] t216277 = true := by
  dsimp only [t216277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224225_ok,t224226_ok]
  decide +kernel
def t216276 : CertTree := (.conflictDup 2 4 7 10)
theorem t216276_ok : checkTreeNode 11 72 14 [5,1,11,9,0,8,2,13,3,4] [] [] t216276 = true := by
  decide +kernel
def t216275 : CertTree := (.conflictDup 1 4 4 6)
theorem t216275_ok : checkTreeNode 11 72 14 [5,1,11,9,13,8,2,0,3,4] [] [] t216275 = true := by
  decide +kernel
def t216274 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216274_ok : checkTreeNode 11 72 14 [5,1,11,9,0,8,2,0,3,4] [13] [] t216274 = true := by
  decide +kernel
def t216273 : CertTree := (.advance 7 9 t224224)
theorem t216273_ok : checkTreeNode 11 72 14 [5,1,0,8,9,10,2,11,3,4] [] [] t216273 = true := by
  dsimp only [t216273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224224_ok]
  decide +kernel
def t216272 : CertTree := (.conflictDup 0 3 7 9)
theorem t216272_ok : checkTreeNode 11 72 14 [5,1,10,8,9,12,2,13,3,4] [] [] t216272 = true := by
  decide +kernel
def t216271 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216271_ok : checkTreeNode 11 72 14 [5,1,10,8,9,12,2,0,3,4] [13] [] t216271 = true := by
  decide +kernel
def t216270 : CertTree := (.advance 0 3 t224223)
theorem t216270_ok : checkTreeNode 11 72 14 [5,1,8,10,12,11,2,0,3,4] [] [] t216270 = true := by
  dsimp only [t216270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224223_ok]
  decide +kernel
def t199944 : CertTree := (.conflictDup 4 7 7 10)
theorem t199944_ok : checkTreeNode 11 72 13 [5,1,0,11,9,8,2,12,3,4] [] [] t199944 = true := by
  decide +kernel
def t199943 : CertTree := (.advance 1 3 t216277)
theorem t199943_ok : checkTreeNode 11 72 13 [5,1,12,11,9,8,2,0,3,4] [] [] t199943 = true := by
  dsimp only [t199943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216277_ok]
  decide +kernel
def t199942 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199942_ok : checkTreeNode 11 72 13 [5,1,0,11,9,8,2,0,3,4] [12] [] t199942 = true := by
  decide +kernel
def t199941 : CertTree := (.conflictDup 4 6 7 10)
theorem t199941_ok : checkTreeNode 11 72 13 [5,1,0,9,11,8,2,12,3,4] [] [] t199941 = true := by
  decide +kernel
def t199940 : CertTree := (.conflictDup 2 4 4 7)
theorem t199940_ok : checkTreeNode 11 72 13 [5,1,12,9,11,8,2,0,3,4] [] [] t199940 = true := by
  decide +kernel
def t199939 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199939_ok : checkTreeNode 11 72 13 [5,1,0,9,11,8,2,0,3,4] [12] [] t199939 = true := by
  decide +kernel
def t199938 : CertTree := (.branch false t216274 [(4,t216275),(7,t216276)])
theorem t199938_ok : checkTreeNode 11 72 13 [5,1,11,9,0,8,2,0,3,4] [] [] t199938 = true := by
  dsimp only [t199938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216274_ok,t216275_ok,t216276_ok]
  decide +kernel
def t199937 : CertTree := (.conflictDup 4 7 7 10)
theorem t199937_ok : checkTreeNode 11 72 13 [5,1,0,10,8,9,2,12,3,4] [] [] t199937 = true := by
  decide +kernel
def t199936 : CertTree := (.conflictDup 0 3 3 5)
theorem t199936_ok : checkTreeNode 11 72 13 [5,1,12,10,8,9,2,0,3,4] [] [] t199936 = true := by
  decide +kernel
def t199935 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199935_ok : checkTreeNode 11 72 13 [5,1,0,10,8,9,2,0,3,4] [12] [] t199935 = true := by
  decide +kernel
def t199934 : CertTree := (.conflictDup 2 4 7 10)
theorem t199934_ok : checkTreeNode 11 72 13 [5,1,10,9,8,0,2,12,3,4] [] [] t199934 = true := by
  decide +kernel
def t199933 : CertTree := (.conflictDup 1 4 4 6)
theorem t199933_ok : checkTreeNode 11 72 13 [5,1,10,9,8,12,2,0,3,4] [] [] t199933 = true := by
  decide +kernel
def t199932 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199932_ok : checkTreeNode 11 72 13 [5,1,10,9,8,0,2,0,3,4] [12] [] t199932 = true := by
  decide +kernel
def t199931 : CertTree := (.conflictDup 4 6 7 10)
theorem t199931_ok : checkTreeNode 11 72 13 [5,1,9,0,8,11,2,12,3,4] [] [] t199931 = true := by
  decide +kernel
def t199930 : CertTree := (.conflictDup 2 4 4 7)
theorem t199930_ok : checkTreeNode 11 72 13 [5,1,9,12,8,11,2,0,3,4] [] [] t199930 = true := by
  decide +kernel
def t199929 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199929_ok : checkTreeNode 11 72 13 [5,1,9,0,8,11,2,0,3,4] [12] [] t199929 = true := by
  decide +kernel
def t199928 : CertTree := (.conflictDup 3 5 7 10)
theorem t199928_ok : checkTreeNode 11 72 13 [5,1,9,11,8,0,2,12,3,4] [] [] t199928 = true := by
  decide +kernel
def t199927 : CertTree := (.conflictDup 2 4 4 6)
theorem t199927_ok : checkTreeNode 11 72 13 [5,1,9,11,8,12,2,0,3,4] [] [] t199927 = true := by
  decide +kernel
def t199926 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199926_ok : checkTreeNode 11 72 13 [5,1,9,11,8,0,2,0,3,4] [12] [] t199926 = true := by
  decide +kernel
def t199925 : CertTree := (.conflictDup 4 6 7 10)
theorem t199925_ok : checkTreeNode 11 72 13 [5,1,0,8,10,9,2,12,3,4] [] [] t199925 = true := by
  decide +kernel
def t199924 : CertTree := (.conflictDup 1 4 4 7)
theorem t199924_ok : checkTreeNode 11 72 13 [5,1,12,8,10,9,2,0,3,4] [] [] t199924 = true := by
  decide +kernel
def t199923 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199923_ok : checkTreeNode 11 72 13 [5,1,0,8,10,9,2,0,3,4] [12] [] t199923 = true := by
  decide +kernel
def t199922 : CertTree := (.advance 6 8 t216273)
theorem t199922_ok : checkTreeNode 11 72 13 [5,1,0,8,9,10,2,11,3,4] [] [] t199922 = true := by
  dsimp only [t199922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216273_ok]
  decide +kernel
def t199921 : CertTree := (.conflictDup 1 4 7 10)
theorem t199921_ok : checkTreeNode 11 72 13 [5,1,10,8,9,0,2,12,3,4] [] [] t199921 = true := by
  decide +kernel
def t199920 : CertTree := (.branch false t216271 [(7,t216272)])
theorem t199920_ok : checkTreeNode 11 72 13 [5,1,10,8,9,12,2,0,3,4] [] [] t199920 = true := by
  dsimp only [t199920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216271_ok,t216272_ok]
  decide +kernel
def t199919 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199919_ok : checkTreeNode 11 72 13 [5,1,10,8,9,0,2,0,3,4] [12] [] t199919 = true := by
  decide +kernel
def t199918 : CertTree := (.conflictDup 0 3 7 9)
theorem t199918_ok : checkTreeNode 11 72 13 [5,1,9,8,0,11,2,12,3,4] [] [] t199918 = true := by
  decide +kernel
def t199917 : CertTree := (.conflictDup 0 4 4 6)
theorem t199917_ok : checkTreeNode 11 72 13 [5,1,9,8,12,11,2,0,3,4] [] [] t199917 = true := by
  decide +kernel
def t199916 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199916_ok : checkTreeNode 11 72 13 [5,1,9,8,0,11,2,0,3,4] [12] [] t199916 = true := by
  decide +kernel
def t199915 : CertTree := (.conflictDup 3 5 7 10)
theorem t199915_ok : checkTreeNode 11 72 13 [5,1,9,8,11,0,2,12,3,4] [] [] t199915 = true := by
  decide +kernel
def t199914 : CertTree := (.conflictDup 0 4 4 6)
theorem t199914_ok : checkTreeNode 11 72 13 [5,1,9,8,11,12,2,0,3,4] [] [] t199914 = true := by
  decide +kernel
def t199913 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199913_ok : checkTreeNode 11 72 13 [5,1,9,8,11,0,2,0,3,4] [12] [] t199913 = true := by
  decide +kernel
def t199912 : CertTree := (.conflictDup 4 6 6 10)
theorem t199912_ok : checkTreeNode 11 72 13 [5,1,8,0,10,11,2,12,3,4] [] [] t199912 = true := by
  decide +kernel
def t199911 : CertTree := (.conflictDup 1 4 4 6)
theorem t199911_ok : checkTreeNode 11 72 13 [5,1,8,12,10,11,2,0,3,4] [] [] t199911 = true := by
  decide +kernel
def t199910 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199910_ok : checkTreeNode 11 72 13 [5,1,8,0,10,11,2,0,3,4] [12] [] t199910 = true := by
  decide +kernel
def t199909 : CertTree := (.conflictDup 2 4 7 10)
theorem t199909_ok : checkTreeNode 11 72 13 [5,1,8,11,10,0,2,12,3,4] [] [] t199909 = true := by
  decide +kernel
def t199908 : CertTree := (.conflictDup 0 3 5 7)
theorem t199908_ok : checkTreeNode 11 72 13 [5,1,8,11,10,12,2,0,3,4] [] [] t199908 = true := by
  decide +kernel
def t199907 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199907_ok : checkTreeNode 11 72 13 [5,1,8,11,10,0,2,0,3,4] [12] [] t199907 = true := by
  decide +kernel
def t199906 : CertTree := (.conflictDup 1 4 7 10)
theorem t199906_ok : checkTreeNode 11 72 13 [5,1,8,10,0,11,2,12,3,4] [] [] t199906 = true := by
  decide +kernel
def t199905 : CertTree := (.advance 5 7 t216270)
theorem t199905_ok : checkTreeNode 11 72 13 [5,1,8,10,12,11,2,0,3,4] [] [] t199905 = true := by
  dsimp only [t199905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216270_ok]
  decide +kernel
def t199904 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199904_ok : checkTreeNode 11 72 13 [5,1,8,10,0,11,2,0,3,4] [12] [] t199904 = true := by
  decide +kernel
def t199903 : CertTree := (.conflictDup 1 4 7 10)
theorem t199903_ok : checkTreeNode 11 72 13 [5,1,8,10,11,0,2,12,3,4] [] [] t199903 = true := by
  decide +kernel
def t199902 : CertTree := (.conflictDup 0 3 5 7)
theorem t199902_ok : checkTreeNode 11 72 13 [5,1,8,10,11,12,2,0,3,4] [] [] t199902 = true := by
  decide +kernel
def t199901 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199901_ok : checkTreeNode 11 72 13 [5,1,8,10,11,0,2,0,3,4] [12] [] t199901 = true := by
  decide +kernel
def t172784 : CertTree := (.dual 2 [(1,p 0x48e18c4),(1,p 0x2108)] [])
theorem t172784_ok : checkTreeNode 11 72 12 [5,1,0,0,9,8,2,11,3,4] [] [] t172784 = true := by
  decide +kernel
def t172783 : CertTree := (.branch false t199942 [(2,t199943),(7,t199944)])
theorem t172783_ok : checkTreeNode 11 72 12 [5,1,0,11,9,8,2,0,3,4] [] [] t172783 = true := by
  dsimp only [t172783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199942_ok,t199943_ok,t199944_ok]
  decide +kernel
def t172782 : CertTree := (.conflictDup 0 3 4 6)
theorem t172782_ok : checkTreeNode 11 72 12 [5,1,11,0,9,8,2,0,3,4] [] [] t172782 = true := by
  decide +kernel
def t172781 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t172781_ok : checkTreeNode 11 72 12 [5,1,0,0,9,8,2,0,3,4] [11] [] t172781 = true := by
  decide +kernel
def t172780 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t172780_ok : checkTreeNode 11 72 12 [5,1,0,9,0,8,2,11,3,4] [] [] t172780 = true := by
  decide +kernel
def t172779 : CertTree := (.branch false t199939 [(2,t199940),(7,t199941)])
theorem t172779_ok : checkTreeNode 11 72 12 [5,1,0,9,11,8,2,0,3,4] [] [] t172779 = true := by
  dsimp only [t172779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199939_ok,t199940_ok,t199941_ok]
  decide +kernel
def t172778 : CertTree := (.advance 1 3 t199938)
theorem t172778_ok : checkTreeNode 11 72 12 [5,1,11,9,0,8,2,0,3,4] [] [] t172778 = true := by
  dsimp only [t172778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199938_ok]
  decide +kernel
def t172777 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t172777_ok : checkTreeNode 11 72 12 [5,1,0,9,0,8,2,0,3,4] [11] [] t172777 = true := by
  decide +kernel
def t172776 : CertTree := (.branch false t199935 [(2,t199936),(7,t199937)])
theorem t172776_ok : checkTreeNode 11 72 12 [5,1,0,10,8,9,2,0,3,4] [] [] t172776 = true := by
  dsimp only [t172776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199935_ok,t199936_ok,t199937_ok]
  decide +kernel
def t172775 : CertTree := (.conflictDup 4 6 7 10)
theorem t172775_ok : checkTreeNode 11 72 12 [5,1,0,9,8,10,2,11,3,4] [] [] t172775 = true := by
  decide +kernel
def t172774 : CertTree := (.conflictDup 1 3 5 7)
theorem t172774_ok : checkTreeNode 11 72 12 [5,1,11,9,8,10,2,0,3,4] [] [] t172774 = true := by
  decide +kernel
def t172773 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172773_ok : checkTreeNode 11 72 12 [5,1,0,9,8,10,2,0,3,4] [11] [] t172773 = true := by
  decide +kernel
def t172772 : CertTree := (.branch false t199932 [(5,t199933),(7,t199934)])
theorem t172772_ok : checkTreeNode 11 72 12 [5,1,10,9,8,0,2,0,3,4] [] [] t172772 = true := by
  dsimp only [t172772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199932_ok,t199933_ok,t199934_ok]
  decide +kernel
def t172771 : CertTree := (.dual 10000 [(294,p 0x3c731458a41852082102),(1471,p 0x1e398a2c420c2104),(588,p 0x1e318a24420c2104),(294,p 0x63182108),(882,p 0x318c)] [])
theorem t172771_ok : checkTreeNode 11 72 12 [5,1,9,0,8,0,2,11,3,4] [] [] t172771 = true := by
  decide +kernel
def t172770 : CertTree := (.branch false t199929 [(3,t199930),(7,t199931)])
theorem t172770_ok : checkTreeNode 11 72 12 [5,1,9,0,8,11,2,0,3,4] [] [] t172770 = true := by
  dsimp only [t172770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199929_ok,t199930_ok,t199931_ok]
  decide +kernel
def t172769 : CertTree := (.branch false t199926 [(5,t199927),(7,t199928)])
theorem t172769_ok : checkTreeNode 11 72 12 [5,1,9,11,8,0,2,0,3,4] [] [] t172769 = true := by
  dsimp only [t172769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199926_ok,t199927_ok,t199928_ok]
  decide +kernel
def t172768 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172768_ok : checkTreeNode 11 72 12 [5,1,9,0,8,0,2,0,3,4] [11] [] t172768 = true := by
  decide +kernel
def t172767 : CertTree := (.branch false t199923 [(2,t199924),(7,t199925)])
theorem t172767_ok : checkTreeNode 11 72 12 [5,1,0,8,10,9,2,0,3,4] [] [] t172767 = true := by
  dsimp only [t172767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199923_ok,t199924_ok,t199925_ok]
  decide +kernel
def t172766 : CertTree := (.advance 5 7 t199922)
theorem t172766_ok : checkTreeNode 11 72 12 [5,1,0,8,9,10,2,11,3,4] [] [] t172766 = true := by
  dsimp only [t172766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199922_ok]
  decide +kernel
def t172765 : CertTree := (.conflictDup 1 3 5 7)
theorem t172765_ok : checkTreeNode 11 72 12 [5,1,11,8,9,10,2,0,3,4] [] [] t172765 = true := by
  decide +kernel
def t172764 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172764_ok : checkTreeNode 11 72 12 [5,1,0,8,9,10,2,0,3,4] [11] [] t172764 = true := by
  decide +kernel
def t172763 : CertTree := (.branch false t199919 [(5,t199920),(7,t199921)])
theorem t172763_ok : checkTreeNode 11 72 12 [5,1,10,8,9,0,2,0,3,4] [] [] t172763 = true := by
  dsimp only [t172763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199919_ok,t199920_ok,t199921_ok]
  decide +kernel
def t172762 : CertTree := (.conflictDup 1 4 7 10)
theorem t172762_ok : checkTreeNode 11 72 12 [5,1,9,8,0,0,2,11,3,4] [] [] t172762 = true := by
  decide +kernel
def t172761 : CertTree := (.branch false t199916 [(4,t199917),(7,t199918)])
theorem t172761_ok : checkTreeNode 11 72 12 [5,1,9,8,0,11,2,0,3,4] [] [] t172761 = true := by
  dsimp only [t172761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199916_ok,t199917_ok,t199918_ok]
  decide +kernel
def t172760 : CertTree := (.branch false t199913 [(5,t199914),(7,t199915)])
theorem t172760_ok : checkTreeNode 11 72 12 [5,1,9,8,11,0,2,0,3,4] [] [] t172760 = true := by
  dsimp only [t172760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199913_ok,t199914_ok,t199915_ok]
  decide +kernel
def t172759 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t172759_ok : checkTreeNode 11 72 12 [5,1,9,8,0,0,2,0,3,4] [11] [] t172759 = true := by
  decide +kernel
def t172758 : CertTree := (.conflictDup 0 3 7 9)
theorem t172758_ok : checkTreeNode 11 72 12 [5,1,8,0,10,0,2,11,3,4] [] [] t172758 = true := by
  decide +kernel
def t172757 : CertTree := (.branch false t199910 [(3,t199911),(7,t199912)])
theorem t172757_ok : checkTreeNode 11 72 12 [5,1,8,0,10,11,2,0,3,4] [] [] t172757 = true := by
  dsimp only [t172757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199910_ok,t199911_ok,t199912_ok]
  decide +kernel
def t172756 : CertTree := (.branch false t199907 [(5,t199908),(7,t199909)])
theorem t172756_ok : checkTreeNode 11 72 12 [5,1,8,11,10,0,2,0,3,4] [] [] t172756 = true := by
  dsimp only [t172756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199907_ok,t199908_ok,t199909_ok]
  decide +kernel
def t172755 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172755_ok : checkTreeNode 11 72 12 [5,1,8,0,10,0,2,0,3,4] [11] [] t172755 = true := by
  decide +kernel
def t172754 : CertTree := (.conflictDup 2 4 7 10)
theorem t172754_ok : checkTreeNode 11 72 12 [5,1,8,10,0,0,2,11,3,4] [] [] t172754 = true := by
  decide +kernel
def t172753 : CertTree := (.branch false t199904 [(4,t199905),(7,t199906)])
theorem t172753_ok : checkTreeNode 11 72 12 [5,1,8,10,0,11,2,0,3,4] [] [] t172753 = true := by
  dsimp only [t172753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199904_ok,t199905_ok,t199906_ok]
  decide +kernel
def t172752 : CertTree := (.branch false t199901 [(5,t199902),(7,t199903)])
theorem t172752_ok : checkTreeNode 11 72 12 [5,1,8,10,11,0,2,0,3,4] [] [] t172752 = true := by
  dsimp only [t172752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199901_ok,t199902_ok,t199903_ok]
  decide +kernel
def t172751 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t172751_ok : checkTreeNode 11 72 12 [5,1,8,10,0,0,2,0,3,4] [11] [] t172751 = true := by
  decide +kernel
def t137755 : CertTree := (.branch false t172781 [(2,t172782),(3,t172783),(7,t172784)])
theorem t137755_ok : checkTreeNode 11 72 11 [5,1,0,0,9,8,2,0,3,4] [] [] t137755 = true := by
  dsimp only [t137755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172781_ok,t172782_ok,t172783_ok,t172784_ok]
  decide +kernel
def t137754 : CertTree := (.branch false t172777 [(2,t172778),(4,t172779),(7,t172780)])
theorem t137754_ok : checkTreeNode 11 72 11 [5,1,0,9,0,8,2,0,3,4] [] [] t137754 = true := by
  dsimp only [t137754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172777_ok,t172778_ok,t172779_ok,t172780_ok]
  decide +kernel
def t137753 : CertTree := (.conflictDup 4 6 7 10)
theorem t137753_ok : checkTreeNode 11 72 11 [5,1,0,0,8,9,2,10,3,4] [] [] t137753 = true := by
  decide +kernel
def t137752 : CertTree := (.advance 5 7 t172776)
theorem t137752_ok : checkTreeNode 11 72 11 [5,1,0,10,8,9,2,0,3,4] [] [] t137752 = true := by
  dsimp only [t137752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172776_ok]
  decide +kernel
def t137751 : CertTree := (.conflictDup 1 3 5 7)
theorem t137751_ok : checkTreeNode 11 72 11 [5,1,10,0,8,9,2,0,3,4] [] [] t137751 = true := by
  decide +kernel
def t137750 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137750_ok : checkTreeNode 11 72 11 [5,1,0,0,8,9,2,0,3,4] [10] [] t137750 = true := by
  decide +kernel
def t137749 : CertTree := (.conflictDup 3 5 7 10)
theorem t137749_ok : checkTreeNode 11 72 11 [5,1,0,9,8,0,2,10,3,4] [] [] t137749 = true := by
  decide +kernel
def t137748 : CertTree := (.branch false t172773 [(2,t172774),(7,t172775)])
theorem t137748_ok : checkTreeNode 11 72 11 [5,1,0,9,8,10,2,0,3,4] [] [] t137748 = true := by
  dsimp only [t137748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172773_ok,t172774_ok,t172775_ok]
  decide +kernel
def t137747 : CertTree := (.advance 1 3 t172772)
theorem t137747_ok : checkTreeNode 11 72 11 [5,1,10,9,8,0,2,0,3,4] [] [] t137747 = true := by
  dsimp only [t137747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172772_ok]
  decide +kernel
def t137746 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137746_ok : checkTreeNode 11 72 11 [5,1,0,9,8,0,2,0,3,4] [10] [] t137746 = true := by
  decide +kernel
def t137745 : CertTree := (.branch false t172768 [(3,t172769),(5,t172770),(7,t172771)])
theorem t137745_ok : checkTreeNode 11 72 11 [5,1,9,0,8,0,2,0,3,4] [] [] t137745 = true := by
  dsimp only [t137745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172768_ok,t172769_ok,t172770_ok,t172771_ok]
  decide +kernel
def t137744 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t137744_ok : checkTreeNode 11 72 11 [5,1,0,8,0,9,2,10,3,4] [] [] t137744 = true := by
  decide +kernel
def t137743 : CertTree := (.advance 5 7 t172767)
theorem t137743_ok : checkTreeNode 11 72 11 [5,1,0,8,10,9,2,0,3,4] [] [] t137743 = true := by
  dsimp only [t137743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172767_ok]
  decide +kernel
def t137742 : CertTree := (.conflictDup 1 3 5 7)
theorem t137742_ok : checkTreeNode 11 72 11 [5,1,10,8,0,9,2,0,3,4] [] [] t137742 = true := by
  decide +kernel
def t137741 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137741_ok : checkTreeNode 11 72 11 [5,1,0,8,0,9,2,0,3,4] [10] [] t137741 = true := by
  decide +kernel
def t137740 : CertTree := (.conflictDup 3 5 7 10)
theorem t137740_ok : checkTreeNode 11 72 11 [5,1,0,8,9,0,2,10,3,4] [] [] t137740 = true := by
  decide +kernel
def t137739 : CertTree := (.branch false t172764 [(2,t172765),(7,t172766)])
theorem t137739_ok : checkTreeNode 11 72 11 [5,1,0,8,9,10,2,0,3,4] [] [] t137739 = true := by
  dsimp only [t137739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172764_ok,t172765_ok,t172766_ok]
  decide +kernel
def t137738 : CertTree := (.advance 1 3 t172763)
theorem t137738_ok : checkTreeNode 11 72 11 [5,1,10,8,9,0,2,0,3,4] [] [] t137738 = true := by
  dsimp only [t137738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172763_ok]
  decide +kernel
def t137737 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137737_ok : checkTreeNode 11 72 11 [5,1,0,8,9,0,2,0,3,4] [10] [] t137737 = true := by
  decide +kernel
def t137736 : CertTree := (.branch false t172759 [(4,t172760),(5,t172761),(7,t172762)])
theorem t137736_ok : checkTreeNode 11 72 11 [5,1,9,8,0,0,2,0,3,4] [] [] t137736 = true := by
  dsimp only [t137736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172759_ok,t172760_ok,t172761_ok,t172762_ok]
  decide +kernel
def t137735 : CertTree := (.dual 10000 [(294,p 0x79e58a41852082102),(1471,p 0x3cf2c420c2104),(588,p 0x3cd24420c2104),(294,p 0x6962108),(882,p 0x1a294a)] [])
theorem t137735_ok : checkTreeNode 11 72 11 [5,1,8,0,0,0,2,10,3,4] [] [] t137735 = true := by
  decide +kernel
def t137734 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t137734_ok : checkTreeNode 11 72 11 [5,1,8,0,0,10,2,0,3,4] [] [] t137734 = true := by
  decide +kernel
def t137733 : CertTree := (.branch false t172755 [(3,t172756),(5,t172757),(7,t172758)])
theorem t137733_ok : checkTreeNode 11 72 11 [5,1,8,0,10,0,2,0,3,4] [] [] t137733 = true := by
  dsimp only [t137733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172755_ok,t172756_ok,t172757_ok,t172758_ok]
  decide +kernel
def t137732 : CertTree := (.branch false t172751 [(4,t172752),(5,t172753),(7,t172754)])
theorem t137732_ok : checkTreeNode 11 72 11 [5,1,8,10,0,0,2,0,3,4] [] [] t137732 = true := by
  dsimp only [t137732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172751_ok,t172752_ok,t172753_ok,t172754_ok]
  decide +kernel
def t137731 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t137731_ok : checkTreeNode 11 72 11 [5,1,8,0,0,0,2,0,3,4] [10] [] t137731 = true := by
  decide +kernel
def t98929 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t98929_ok : checkTreeNode 11 72 10 [5,1,0,0,0,8,2,9,3,4] [] [] t98929 = true := by
  decide +kernel
def t98928 : CertTree := (.advance 5 7 t137755)
theorem t98928_ok : checkTreeNode 11 72 10 [5,1,0,0,9,8,2,0,3,4] [] [] t98928 = true := by
  dsimp only [t98928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137755_ok]
  decide +kernel
def t98927 : CertTree := (.advance 5 7 t137754)
theorem t98927_ok : checkTreeNode 11 72 10 [5,1,0,9,0,8,2,0,3,4] [] [] t98927 = true := by
  dsimp only [t98927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137754_ok]
  decide +kernel
def t98926 : CertTree := (.conflictDup 1 3 5 7)
theorem t98926_ok : checkTreeNode 11 72 10 [5,1,9,0,0,8,2,0,3,4] [] [] t98926 = true := by
  decide +kernel
def t98925 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98925_ok : checkTreeNode 11 72 10 [5,1,0,0,0,8,2,0,3,4] [9] [] t98925 = true := by
  decide +kernel
def t98924 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t98924_ok : checkTreeNode 11 72 10 [5,1,0,0,8,0,2,9,3,4] [] [] t98924 = true := by
  decide +kernel
def t98923 : CertTree := (.branch false t137750 [(2,t137751),(3,t137752),(7,t137753)])
theorem t98923_ok : checkTreeNode 11 72 10 [5,1,0,0,8,9,2,0,3,4] [] [] t98923 = true := by
  dsimp only [t98923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137750_ok,t137751_ok,t137752_ok,t137753_ok]
  decide +kernel
def t98922 : CertTree := (.branch false t137746 [(2,t137747),(5,t137748),(7,t137749)])
theorem t98922_ok : checkTreeNode 11 72 10 [5,1,0,9,8,0,2,0,3,4] [] [] t98922 = true := by
  dsimp only [t98922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137746_ok,t137747_ok,t137748_ok,t137749_ok]
  decide +kernel
def t98921 : CertTree := (.advance 1 3 t137745)
theorem t98921_ok : checkTreeNode 11 72 10 [5,1,9,0,8,0,2,0,3,4] [] [] t98921 = true := by
  dsimp only [t98921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137745_ok]
  decide +kernel
def t98920 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98920_ok : checkTreeNode 11 72 10 [5,1,0,0,8,0,2,0,3,4] [9] [] t98920 = true := by
  decide +kernel
def t98919 : CertTree := (.dual 3 [(1,p 0x79a29481c318818c2)] [])
theorem t98919_ok : checkTreeNode 11 72 10 [5,1,0,8,0,0,2,9,3,4] [] [] t98919 = true := by
  decide +kernel
def t98918 : CertTree := (.branch false t137741 [(2,t137742),(4,t137743),(7,t137744)])
theorem t98918_ok : checkTreeNode 11 72 10 [5,1,0,8,0,9,2,0,3,4] [] [] t98918 = true := by
  dsimp only [t98918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137741_ok,t137742_ok,t137743_ok,t137744_ok]
  decide +kernel
def t98917 : CertTree := (.branch false t137737 [(2,t137738),(5,t137739),(7,t137740)])
theorem t98917_ok : checkTreeNode 11 72 10 [5,1,0,8,9,0,2,0,3,4] [] [] t98917 = true := by
  dsimp only [t98917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137737_ok,t137738_ok,t137739_ok,t137740_ok]
  decide +kernel
def t98916 : CertTree := (.advance 1 3 t137736)
theorem t98916_ok : checkTreeNode 11 72 10 [5,1,9,8,0,0,2,0,3,4] [] [] t98916 = true := by
  dsimp only [t98916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137736_ok]
  decide +kernel
def t98915 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98915_ok : checkTreeNode 11 72 10 [5,1,0,8,0,0,2,0,3,4] [9] [] t98915 = true := by
  decide +kernel
def t98914 : CertTree := (.branch false t137731 [(3,t137732),(4,t137733),(5,t137734),(7,t137735)])
theorem t98914_ok : checkTreeNode 11 72 10 [5,1,8,0,0,0,2,0,3,4] [] [] t98914 = true := by
  dsimp only [t98914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137731_ok,t137732_ok,t137733_ok,t137734_ok,t137735_ok]
  decide +kernel
def t60865 : CertTree := (.dual 1 [(1,p 0x1a59218c6)] [])
theorem t60865_ok : checkTreeNode 11 72 9 [5,1,0,0,0,0,2,8,3,4] [] [] t60865 = true := by
  decide +kernel
def t60864 : CertTree := (.branch false t98925 [(2,t98926),(3,t98927),(4,t98928),(7,t98929)])
theorem t60864_ok : checkTreeNode 11 72 9 [5,1,0,0,0,8,2,0,3,4] [] [] t60864 = true := by
  dsimp only [t60864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98925_ok,t98926_ok,t98927_ok,t98928_ok,t98929_ok]
  decide +kernel
def t60863 : CertTree := (.branch false t98920 [(2,t98921),(3,t98922),(5,t98923),(7,t98924)])
theorem t60863_ok : checkTreeNode 11 72 9 [5,1,0,0,8,0,2,0,3,4] [] [] t60863 = true := by
  dsimp only [t60863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98920_ok,t98921_ok,t98922_ok,t98923_ok,t98924_ok]
  decide +kernel
def t60862 : CertTree := (.branch false t98915 [(2,t98916),(4,t98917),(5,t98918),(7,t98919)])
theorem t60862_ok : checkTreeNode 11 72 9 [5,1,0,8,0,0,2,0,3,4] [] [] t60862 = true := by
  dsimp only [t60862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98915_ok,t98916_ok,t98917_ok,t98918_ok,t98919_ok]
  decide +kernel
def t60861 : CertTree := (.advance 1 3 t98914)
theorem t60861_ok : checkTreeNode 11 72 9 [5,1,8,0,0,0,2,0,3,4] [] [] t60861 = true := by
  dsimp only [t60861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98914_ok]
  decide +kernel
def t60860 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t60860_ok : checkTreeNode 11 72 9 [5,1,0,0,0,0,2,0,3,4] [8] [] t60860 = true := by
  decide +kernel
def t31075 : CertTree := (.branch false t60860 [(2,t60861),(3,t60862),(4,t60863),(5,t60864),(7,t60865)])
theorem t31075_ok : checkTreeNode 11 72 8 [5,1,0,0,0,0,2,0,3,4] [] [] t31075 = true := by
  dsimp only [t31075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60860_ok,t60861_ok,t60862_ok,t60863_ok,t60864_ok,t60865_ok]
  decide +kernel
def t13009 : CertTree := (.dual 10001 [(1250,p 0xa9483913cb14830a4109),(313,p 0x890838f3c91083084107),(312,p 0x21081e5884207),(313,p 0x842078a5287),(312,p 0x78a5287),(625,p 0x68a5285)] [])
theorem t13009_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,2,0,6,3] [] [] t13009 = true := by
  decide +kernel
def t13008 : CertTree := (.dual 10002 [(395,p 0x15292814939544d14830a4109),(789,p 0x15292814939134b14830a4109),(132,p 0xa9494113491083084107),(263,p 0xa94940d3491083084107),(132,p 0x1529281a6884207),(1842,p 0x68a5285),(131,p 0x318c)] [])
theorem t13008_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,2,6,0,3] [] [] t13008 = true := by
  decide +kernel
def t13007 : CertTree := (.dual 9999 [(349,p 0x1554a41c520c44f1c830e410b),(441,p 0x1554941c420c3c91083084107),(644,p 0xaa2420e3491083084107),(643,p 0x1544841c6884207),(644,p 0x1544841c5884207),(569,p 0xa4a45884205)] [])
theorem t13007_ok : checkTreeNode 11 72 7 [0,1,4,0,0,6,2,0,0,3] [] [] t13007 = true := by
  decide +kernel
def t13006 : CertTree := (.dual 10000 [(1064,p 0x1554a41c88e628b14830a4109),(425,p 0x1544841c78e628b1083084107),(851,p 0x2a890838f18c5084207),(213,p 0x29290e6307),(638,p 0x129485)] [])
theorem t13006_ok : checkTreeNode 11 72 7 [0,1,4,0,6,0,2,0,0,3] [] [] t13006 = true := by
  decide +kernel
def t13005 : CertTree := (.dual 16 [(2,p 0x1554a41c89e294814a30a5107),(1,p 0x1544841c78e5287),(1,p 0xa4a478a5287),(4,p 0x3)] [])
theorem t13005_ok : checkTreeNode 11 72 7 [0,1,4,6,0,0,2,0,0,3] [] [] t13005 = true := by
  decide +kernel
def t13004 : CertTree := (.dual 20 [(2,p 0x1554a41c89e58a41852082102),(1,p 0xaa2420e3cd24420c2104),(1,p 0x1544841c79a2108),(2,p 0x5484207962108),(2,p 0x294a)] [])
theorem t13004_ok : checkTreeNode 11 72 7 [6,1,4,0,0,0,2,0,0,3] [] [] t13004 = true := by
  decide +kernel
def t13003 : CertTree := (.dual 30 [(1,p 0x2aa94839544f18830a410b),(2,p 0x2aa9483913cd1483084109),(2,p 0x1529081e68a4207),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t13003_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,2,0,0,3] [6] [] t13003 = true := by
  decide +kernel
def t12995 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12995_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,2,6,3,4] [] [] t12995 = true := by
  decide +kernel
def t12994 : CertTree := (.dual 10002 [(565,p 0x54a41c520c29051e78e310b),(218,p 0x54a41c520c21051e4883107),(521,p 0x112107123863107),(261,p 0x84205),(522,p 0x5)] [])
theorem t12994_ok : checkTreeNode 11 72 7 [0,1,0,0,5,6,2,0,3,4] [] [] t12994 = true := by
  decide +kernel
def t12993 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t12993_ok : checkTreeNode 11 72 7 [0,1,0,6,5,0,2,0,3,4] [] [] t12993 = true := by
  decide +kernel
def t12992 : CertTree := (.conflictDup 1 3 8 10)
theorem t12992_ok : checkTreeNode 11 72 7 [0,1,6,0,5,0,2,0,3,4] [] [] t12992 = true := by
  decide +kernel
def t12991 : CertTree := (.conflictDup 0 2 8 10)
theorem t12991_ok : checkTreeNode 11 72 7 [6,1,0,0,5,0,2,0,3,4] [] [] t12991 = true := by
  decide +kernel
def t12990 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12990_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,2,0,3,4] [6] [] t12990 = true := by
  decide +kernel
def t12989 : CertTree := (.dual 30 [(1,p 0x1544729068a310b),(2,p 0x113c62905883109),(2,p 0xf3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t12989_ok : checkTreeNode 11 72 7 [0,1,0,5,0,0,2,6,3,4] [] [] t12989 = true := by
  decide +kernel
def t12988 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12988_ok : checkTreeNode 11 72 7 [0,1,0,5,0,6,2,0,3,4] [] [] t12988 = true := by
  decide +kernel
def t12987 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t12987_ok : checkTreeNode 11 72 7 [0,1,0,5,6,0,2,0,3,4] [] [] t12987 = true := by
  decide +kernel
def t12986 : CertTree := (.conflictDup 1 3 8 10)
theorem t12986_ok : checkTreeNode 11 72 7 [0,1,6,5,0,0,2,0,3,4] [] [] t12986 = true := by
  decide +kernel
def t12985 : CertTree := (.conflictDup 0 2 8 10)
theorem t12985_ok : checkTreeNode 11 72 7 [6,1,0,5,0,0,2,0,3,4] [] [] t12985 = true := by
  decide +kernel
def t12984 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t12984_ok : checkTreeNode 11 72 7 [0,1,0,5,0,0,2,0,3,4] [6] [] t12984 = true := by
  decide +kernel
def t12983 : CertTree := (.advance 8 10 t31075)
theorem t12983_ok : checkTreeNode 11 72 7 [5,1,0,0,0,0,2,0,3,4] [] [] t12983 = true := by
  dsimp only [t12983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31075_ok]
  decide +kernel
def t4161 : CertTree := (.branch false t13003 [(0,t13004),(3,t13005),(4,t13006),(5,t13007),(7,t13008),(8,t13009)])
theorem t4161_ok : checkTreeNode 11 72 6 [0,1,4,0,0,0,2,0,0,3] [] [] t4161 = true := by
  dsimp only [t4161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13003_ok,t13004_ok,t13005_ok,t13006_ok,t13007_ok,t13008_ok,t13009_ok]
  decide +kernel
def t4159 : CertTree := (.conflictDup 6 8 8 10)
theorem t4159_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,2,5,3,4] [] [] t4159 = true := by
  decide +kernel
def t4158 : CertTree := (.conflictDup 5 7 8 10)
theorem t4158_ok : checkTreeNode 11 72 6 [0,1,0,0,0,5,2,0,3,4] [] [] t4158 = true := by
  decide +kernel
def t4157 : CertTree := (.branch false t12990 [(0,t12991),(2,t12992),(3,t12993),(5,t12994),(7,t12995)])
theorem t4157_ok : checkTreeNode 11 72 6 [0,1,0,0,5,0,2,0,3,4] [] [] t4157 = true := by
  dsimp only [t4157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12990_ok,t12991_ok,t12992_ok,t12993_ok,t12994_ok,t12995_ok]
  decide +kernel
def t4156 : CertTree := (.branch false t12984 [(0,t12985),(2,t12986),(4,t12987),(5,t12988),(7,t12989)])
theorem t4156_ok : checkTreeNode 11 72 6 [0,1,0,5,0,0,2,0,3,4] [] [] t4156 = true := by
  dsimp only [t4156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12984_ok,t12985_ok,t12986_ok,t12987_ok,t12988_ok,t12989_ok]
  decide +kernel
def t4155 : CertTree := (.dual 9999 [(769,p 0xa9483913cb14830a4109),(769,p 0xa94838f3cb1083084107),(770,p 0x1e5884205),(769,p 0x1a5884205),(769,p 0x68a5285)] [])
theorem t4155_ok : checkTreeNode 11 72 6 [0,1,5,0,0,0,2,0,3,4] [] [] t4155 = true := by
  decide +kernel
def t4154 : CertTree := (.advance 0 2 t12983)
theorem t4154_ok : checkTreeNode 11 72 6 [5,1,0,0,0,0,2,0,3,4] [] [] t4154 = true := by
  dsimp only [t4154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12983_ok]
  decide +kernel
def t4153 : CertTree := (.dual 30 [(1,p 0x1529072a89e68a310b),(2,p 0x1529072279a5883109),(2,p 0x29081e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t4153_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,2,0,3,4] [5] [] t4153 = true := by
  decide +kernel
def t1006 : CertTree := (.advance 1 3 t4161)
theorem t1006_ok : checkTreeNode 11 72 5 [0,1,4,0,0,0,2,0,0,3] [] [] t1006 = true := by
  dsimp only [t1006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4161_ok]
  decide +kernel
def t1004 : CertTree := (.dual 30 [(1,p 0x55529072a89e68a310b),(2,p 0x55529072279a5883109),(2,p 0x1529081e6963863107),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t1004_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,2,0,0,3] [4] [] t1004 = true := by
  decide +kernel
def t1003 : CertTree := (.branch false t4153 [(0,t4154),(2,t4155),(3,t4156),(4,t4157),(5,t4158),(7,t4159)])
theorem t1003_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,2,0,3,4] [] [] t1003 = true := by
  dsimp only [t1003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4153_ok,t4154_ok,t4155_ok,t4156_ok,t4157_ok,t4158_ok,t4159_ok]
  decide +kernel
end Pure11L72
