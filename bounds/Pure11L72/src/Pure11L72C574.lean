import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230233 : CertTree := (.conflictDup 1 6 6 9)
theorem t230233_ok : checkTreeNode 11 72 18 [3,6,1,14,8,4,17,5,11,2] [] [] t230233 = true := by
  decide +kernel
def t230232 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230232_ok : checkTreeNode 11 72 18 [3,6,1,14,8,4,0,5,11,2] [17] [] t230232 = true := by
  decide +kernel
def t229607 : CertTree := (.branch false t230232 [(6,t230233)])
theorem t229607_ok : checkTreeNode 11 72 17 [3,6,1,14,8,4,0,5,11,2] [] [] t229607 = true := by
  dsimp only [t229607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230232_ok,t230233_ok]
  decide +kernel
def t228020 : CertTree := (.conflictDup 0 4 6 10)
theorem t228020_ok : checkTreeNode 11 72 16 [3,8,1,15,13,4,6,14,5,2] [] [] t228020 = true := by
  decide +kernel
def t228019 : CertTree := (.dual 1 [] [])
theorem t228019_ok : checkTreeNode 11 72 16 [3,8,1,0,13,4,6,14,5,2] [15] [] t228019 = true := by
  decide +kernel
def t228018 : CertTree := (.conflictDup 3 5 7 10)
theorem t228018_ok : checkTreeNode 11 72 16 [3,8,1,15,6,4,13,14,5,2] [] [] t228018 = true := by
  decide +kernel
def t228017 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228017_ok : checkTreeNode 11 72 16 [3,8,1,0,6,4,13,14,5,2] [15] [] t228017 = true := by
  decide +kernel
def t228016 : CertTree := (.advance 7 9 t229607)
theorem t228016_ok : checkTreeNode 11 72 16 [3,6,1,14,8,4,0,5,11,2] [] [] t228016 = true := by
  dsimp only [t228016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229607_ok]
  decide +kernel
def t228015 : CertTree := (.conflictDup 3 5 7 10)
theorem t228015_ok : checkTreeNode 11 72 16 [3,7,1,15,5,4,13,6,12,2] [] [] t228015 = true := by
  decide +kernel
def t228014 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228014_ok : checkTreeNode 11 72 16 [3,7,1,0,5,4,13,6,12,2] [15] [] t228014 = true := by
  decide +kernel
def t224912 : CertTree := (.conflictDup 2 5 5 7)
theorem t224912_ok : checkTreeNode 11 72 15 [3,0,1,9,8,4,14,6,5,2] [] [] t224912 = true := by
  decide +kernel
def t224911 : CertTree := (.conflictDup 0 2 3 5)
theorem t224911_ok : checkTreeNode 11 72 15 [3,14,1,9,8,4,0,6,5,2] [] [] t224911 = true := by
  decide +kernel
def t224910 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t224910_ok : checkTreeNode 11 72 15 [3,0,1,9,8,4,0,6,5,2] [14] [] t224910 = true := by
  decide +kernel
def t224909 : CertTree := (.conflictDup 4 6 7 9)
theorem t224909_ok : checkTreeNode 11 72 15 [3,8,1,0,14,4,6,13,5,2] [] [] t224909 = true := by
  decide +kernel
def t224908 : CertTree := (.conflictDup 0 4 6 10)
theorem t224908_ok : checkTreeNode 11 72 15 [3,8,1,14,0,4,6,13,5,2] [] [] t224908 = true := by
  decide +kernel
def t224907 : CertTree := (.dual 1 [] [])
theorem t224907_ok : checkTreeNode 11 72 15 [3,8,1,0,0,4,6,13,5,2] [14] [] t224907 = true := by
  decide +kernel
def t224906 : CertTree := (.branch false t228019 [(3,t228020)])
theorem t224906_ok : checkTreeNode 11 72 15 [3,8,1,0,13,4,6,14,5,2] [] [] t224906 = true := by
  dsimp only [t224906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228019_ok,t228020_ok]
  decide +kernel
def t224905 : CertTree := (.conflictDup 1 4 4 7)
theorem t224905_ok : checkTreeNode 11 72 15 [3,8,1,14,13,4,6,0,5,2] [] [] t224905 = true := by
  decide +kernel
def t224904 : CertTree := (.dual 1 [(1,p 0x84202106)] [])
theorem t224904_ok : checkTreeNode 11 72 15 [3,8,1,0,13,4,6,0,5,2] [14] [] t224904 = true := by
  decide +kernel
def t224903 : CertTree := (.conflictDup 5 7 7 9)
theorem t224903_ok : checkTreeNode 11 72 15 [3,8,1,0,6,4,14,13,5,2] [] [] t224903 = true := by
  decide +kernel
def t224902 : CertTree := (.conflictDup 3 5 7 10)
theorem t224902_ok : checkTreeNode 11 72 15 [3,8,1,14,6,4,0,13,5,2] [] [] t224902 = true := by
  decide +kernel
def t224901 : CertTree := (.dual 1 [] [])
theorem t224901_ok : checkTreeNode 11 72 15 [3,8,1,0,6,4,0,13,5,2] [14] [] t224901 = true := by
  decide +kernel
def t224900 : CertTree := (.branch false t228017 [(3,t228018)])
theorem t224900_ok : checkTreeNode 11 72 15 [3,8,1,0,6,4,13,14,5,2] [] [] t224900 = true := by
  dsimp only [t224900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228017_ok,t228018_ok]
  decide +kernel
def t224899 : CertTree := (.conflictDup 1 4 4 7)
theorem t224899_ok : checkTreeNode 11 72 15 [3,8,1,14,6,4,13,0,5,2] [] [] t224899 = true := by
  decide +kernel
def t224898 : CertTree := (.dual 1 [(1,p 0x84202106)] [])
theorem t224898_ok : checkTreeNode 11 72 15 [3,8,1,0,6,4,13,0,5,2] [14] [] t224898 = true := by
  decide +kernel
def t224897 : CertTree := (.conflictDup 5 7 7 10)
theorem t224897_ok : checkTreeNode 11 72 15 [3,6,1,0,8,4,14,5,11,2] [] [] t224897 = true := by
  decide +kernel
def t224896 : CertTree := (.advance 2 4 t228016)
theorem t224896_ok : checkTreeNode 11 72 15 [3,6,1,14,8,4,0,5,11,2] [] [] t224896 = true := by
  dsimp only [t224896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228016_ok]
  decide +kernel
def t224895 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t224895_ok : checkTreeNode 11 72 15 [3,6,1,0,8,4,0,5,11,2] [14] [] t224895 = true := by
  decide +kernel
def t224894 : CertTree := (.branch false t228014 [(3,t228015)])
theorem t224894_ok : checkTreeNode 11 72 15 [3,7,1,0,5,4,13,6,12,2] [] [] t224894 = true := by
  dsimp only [t224894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228014_ok,t228015_ok]
  decide +kernel
def t218002 : CertTree := (.branch false t224910 [(1,t224911),(6,t224912)])
theorem t218002_ok : checkTreeNode 11 72 14 [3,0,1,9,8,4,0,6,5,2] [] [] t218002 = true := by
  dsimp only [t218002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224910_ok,t224911_ok,t224912_ok]
  decide +kernel
def t218001 : CertTree := (.conflictDup 1 4 7 10)
theorem t218001_ok : checkTreeNode 11 72 14 [3,11,1,8,0,4,6,13,5,2] [] [] t218001 = true := by
  decide +kernel
def t218000 : CertTree := (.conflictDup 0 4 4 7)
theorem t218000_ok : checkTreeNode 11 72 14 [3,11,1,8,13,4,6,0,5,2] [] [] t218000 = true := by
  decide +kernel
def t217999 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217999_ok : checkTreeNode 11 72 14 [3,11,1,8,0,4,6,0,5,2] [13] [] t217999 = true := by
  decide +kernel
def t217998 : CertTree := (.branch false t224907 [(3,t224908),(4,t224909)])
theorem t217998_ok : checkTreeNode 11 72 14 [3,8,1,0,0,4,6,13,5,2] [] [] t217998 = true := by
  dsimp only [t217998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224907_ok,t224908_ok,t224909_ok]
  decide +kernel
def t217997 : CertTree := (.branch false t224904 [(3,t224905),(7,t224906)])
theorem t217997_ok : checkTreeNode 11 72 14 [3,8,1,0,13,4,6,0,5,2] [] [] t217997 = true := by
  dsimp only [t217997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224904_ok,t224905_ok,t224906_ok]
  decide +kernel
def t217996 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t217996_ok : checkTreeNode 11 72 14 [3,8,1,13,0,4,6,0,5,2] [] [] t217996 = true := by
  decide +kernel
def t217995 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t217995_ok : checkTreeNode 11 72 14 [3,8,1,0,0,4,6,0,5,2] [13] [] t217995 = true := by
  decide +kernel
def t217994 : CertTree := (.branch false t224901 [(3,t224902),(6,t224903)])
theorem t217994_ok : checkTreeNode 11 72 14 [3,8,1,0,6,4,0,13,5,2] [] [] t217994 = true := by
  dsimp only [t217994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224901_ok,t224902_ok,t224903_ok]
  decide +kernel
def t217993 : CertTree := (.branch false t224898 [(3,t224899),(7,t224900)])
theorem t217993_ok : checkTreeNode 11 72 14 [3,8,1,0,6,4,13,0,5,2] [] [] t217993 = true := by
  dsimp only [t217993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224898_ok,t224899_ok,t224900_ok]
  decide +kernel
def t217992 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t217992_ok : checkTreeNode 11 72 14 [3,8,1,13,6,4,0,0,5,2] [] [] t217992 = true := by
  decide +kernel
def t217991 : CertTree := (.dual 2 [(1,p 0x1ce7122106)] [])
theorem t217991_ok : checkTreeNode 11 72 14 [3,8,1,0,6,4,0,0,5,2] [13] [] t217991 = true := by
  decide +kernel
def t217990 : CertTree := (.branch false t224895 [(3,t224896),(6,t224897)])
theorem t217990_ok : checkTreeNode 11 72 14 [3,6,1,0,8,4,0,5,11,2] [] [] t217990 = true := by
  dsimp only [t217990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224895_ok,t224896_ok,t224897_ok]
  decide +kernel
def t217989 : CertTree := (.conflictDup 5 7 8 10)
theorem t217989_ok : checkTreeNode 11 72 14 [3,6,1,0,8,4,11,5,13,2] [] [] t217989 = true := by
  decide +kernel
def t217988 : CertTree := (.conflictDup 1 4 5 8)
theorem t217988_ok : checkTreeNode 11 72 14 [3,6,1,13,8,4,11,5,0,2] [] [] t217988 = true := by
  decide +kernel
def t217987 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217987_ok : checkTreeNode 11 72 14 [3,6,1,0,8,4,11,5,0,2] [13] [] t217987 = true := by
  decide +kernel
def t217986 : CertTree := (.conflictDup 0 4 7 9)
theorem t217986_ok : checkTreeNode 11 72 14 [3,11,1,6,0,4,5,13,8,2] [] [] t217986 = true := by
  decide +kernel
def t217985 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t217985_ok : checkTreeNode 11 72 14 [3,11,1,6,13,4,5,0,8,2] [] [] t217985 = true := by
  decide +kernel
def t217984 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217984_ok : checkTreeNode 11 72 14 [3,11,1,6,0,4,5,0,8,2] [13] [] t217984 = true := by
  decide +kernel
def t217983 : CertTree := (.advance 8 10 t224894)
theorem t217983_ok : checkTreeNode 11 72 14 [3,7,1,0,5,4,13,6,12,2] [] [] t217983 = true := by
  dsimp only [t217983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224894_ok]
  decide +kernel
def t217982 : CertTree := (.conflictDup 2 4 8 10)
theorem t217982_ok : checkTreeNode 11 72 14 [3,7,1,13,5,4,0,6,12,2] [] [] t217982 = true := by
  decide +kernel
def t217981 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t217981_ok : checkTreeNode 11 72 14 [3,7,1,0,5,4,0,6,12,2] [13] [] t217981 = true := by
  decide +kernel
def t217980 : CertTree := (.conflictDup 4 7 7 10)
theorem t217980_ok : checkTreeNode 11 72 14 [3,7,1,0,5,4,12,6,13,2] [] [] t217980 = true := by
  decide +kernel
def t217979 : CertTree := (.conflictDup 3 5 6 8)
theorem t217979_ok : checkTreeNode 11 72 14 [3,7,1,13,5,4,12,6,0,2] [] [] t217979 = true := by
  decide +kernel
def t217978 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217978_ok : checkTreeNode 11 72 14 [3,7,1,0,5,4,12,6,0,2] [13] [] t217978 = true := by
  decide +kernel
def t203637 : CertTree := (.advance 7 10 t218002)
theorem t203637_ok : checkTreeNode 11 72 13 [3,0,1,9,8,4,0,6,5,2] [] [] t203637 = true := by
  dsimp only [t203637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218002_ok]
  decide +kernel
def t203636 : CertTree := (.conflictDup 2 6 6 9)
theorem t203636_ok : checkTreeNode 11 72 13 [3,0,1,8,10,4,12,6,5,2] [] [] t203636 = true := by
  decide +kernel
def t203635 : CertTree := (.conflictDup 1 3 7 10)
theorem t203635_ok : checkTreeNode 11 72 13 [3,12,1,8,10,4,0,6,5,2] [] [] t203635 = true := by
  decide +kernel
def t203634 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203634_ok : checkTreeNode 11 72 13 [3,0,1,8,10,4,0,6,5,2] [12] [] t203634 = true := by
  decide +kernel
def t203633 : CertTree := (.conflictDup 4 6 7 9)
theorem t203633_ok : checkTreeNode 11 72 13 [3,0,1,8,12,4,6,11,5,2] [] [] t203633 = true := by
  decide +kernel
def t203632 : CertTree := (.conflictDup 0 3 7 9)
theorem t203632_ok : checkTreeNode 11 72 13 [3,12,1,8,0,4,6,11,5,2] [] [] t203632 = true := by
  decide +kernel
def t203631 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t203631_ok : checkTreeNode 11 72 13 [3,0,1,8,0,4,6,11,5,2] [12] [] t203631 = true := by
  decide +kernel
def t203630 : CertTree := (.conflictDup 3 5 7 10)
theorem t203630_ok : checkTreeNode 11 72 13 [3,0,1,8,11,4,6,12,5,2] [] [] t203630 = true := by
  decide +kernel
def t203629 : CertTree := (.conflictDup 1 4 4 7)
theorem t203629_ok : checkTreeNode 11 72 13 [3,12,1,8,11,4,6,0,5,2] [] [] t203629 = true := by
  decide +kernel
def t203628 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t203628_ok : checkTreeNode 11 72 13 [3,0,1,8,11,4,6,0,5,2] [12] [] t203628 = true := by
  decide +kernel
def t203627 : CertTree := (.branch false t217999 [(4,t218000),(7,t218001)])
theorem t203627_ok : checkTreeNode 11 72 13 [3,11,1,8,0,4,6,0,5,2] [] [] t203627 = true := by
  dsimp only [t203627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217999_ok,t218000_ok,t218001_ok]
  decide +kernel
def t203626 : CertTree := (.branch false t217995 [(3,t217996),(4,t217997),(7,t217998)])
theorem t203626_ok : checkTreeNode 11 72 13 [3,8,1,0,0,4,6,0,5,2] [] [] t203626 = true := by
  dsimp only [t203626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217995_ok,t217996_ok,t217997_ok,t217998_ok]
  decide +kernel
def t203625 : CertTree := (.branch false t217991 [(3,t217992),(6,t217993),(7,t217994)])
theorem t203625_ok : checkTreeNode 11 72 13 [3,8,1,0,6,4,0,0,5,2] [] [] t203625 = true := by
  dsimp only [t203625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217991_ok,t217992_ok,t217993_ok,t217994_ok]
  decide +kernel
def t203624 : CertTree := (.advance 8 10 t217990)
theorem t203624_ok : checkTreeNode 11 72 13 [3,6,1,0,8,4,0,5,11,2] [] [] t203624 = true := by
  dsimp only [t203624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217990_ok]
  decide +kernel
def t203623 : CertTree := (.branch false t217987 [(3,t217988),(8,t217989)])
theorem t203623_ok : checkTreeNode 11 72 13 [3,6,1,0,8,4,11,5,0,2] [] [] t203623 = true := by
  dsimp only [t203623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217987_ok,t217988_ok,t217989_ok]
  decide +kernel
def t203622 : CertTree := (.branch false t217984 [(4,t217985),(7,t217986)])
theorem t203622_ok : checkTreeNode 11 72 13 [3,11,1,6,0,4,5,0,8,2] [] [] t203622 = true := by
  dsimp only [t203622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217984_ok,t217985_ok,t217986_ok]
  decide +kernel
def t203621 : CertTree := (.branch false t217981 [(3,t217982),(6,t217983)])
theorem t203621_ok : checkTreeNode 11 72 13 [3,7,1,0,5,4,0,6,12,2] [] [] t203621 = true := by
  dsimp only [t203621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217981_ok,t217982_ok,t217983_ok]
  decide +kernel
def t203620 : CertTree := (.branch false t217978 [(3,t217979),(8,t217980)])
theorem t203620_ok : checkTreeNode 11 72 13 [3,7,1,0,5,4,12,6,0,2] [] [] t203620 = true := by
  dsimp only [t203620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217978_ok,t217979_ok,t217980_ok]
  decide +kernel
def t203619 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t203619_ok : checkTreeNode 11 72 13 [3,7,1,12,5,4,0,6,0,2] [] [] t203619 = true := by
  decide +kernel
def t203618 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t203618_ok : checkTreeNode 11 72 13 [3,7,1,0,5,4,0,6,0,2] [12] [] t203618 = true := by
  decide +kernel
def t177693 : CertTree := (.advance 4 6 t203637)
theorem t177693_ok : checkTreeNode 11 72 12 [3,0,1,9,8,4,0,6,5,2] [] [] t177693 = true := by
  dsimp only [t177693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203637_ok]
  decide +kernel
def t177692 : CertTree := (.branch false t203634 [(1,t203635),(6,t203636)])
theorem t177692_ok : checkTreeNode 11 72 12 [3,0,1,8,10,4,0,6,5,2] [] [] t177692 = true := by
  dsimp only [t177692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203634_ok,t203635_ok,t203636_ok]
  decide +kernel
def t177691 : CertTree := (.branch false t203631 [(1,t203632),(4,t203633)])
theorem t177691_ok : checkTreeNode 11 72 12 [3,0,1,8,0,4,6,11,5,2] [] [] t177691 = true := by
  dsimp only [t177691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203631_ok,t203632_ok,t203633_ok]
  decide +kernel
def t177690 : CertTree := (.branch false t203628 [(1,t203629),(7,t203630)])
theorem t177690_ok : checkTreeNode 11 72 12 [3,0,1,8,11,4,6,0,5,2] [] [] t177690 = true := by
  dsimp only [t177690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203628_ok,t203629_ok,t203630_ok]
  decide +kernel
def t177689 : CertTree := (.advance 1 3 t203627)
theorem t177689_ok : checkTreeNode 11 72 12 [3,11,1,8,0,4,6,0,5,2] [] [] t177689 = true := by
  dsimp only [t177689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203627_ok]
  decide +kernel
def t177688 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177688_ok : checkTreeNode 11 72 12 [3,0,1,8,0,4,6,0,5,2] [11] [] t177688 = true := by
  decide +kernel
def t177687 : CertTree := (.advance 0 3 t203626)
theorem t177687_ok : checkTreeNode 11 72 12 [3,8,1,0,0,4,6,0,5,2] [] [] t177687 = true := by
  dsimp only [t177687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203626_ok]
  decide +kernel
def t177686 : CertTree := (.advance 0 3 t203625)
theorem t177686_ok : checkTreeNode 11 72 12 [3,8,1,0,6,4,0,0,5,2] [] [] t177686 = true := by
  dsimp only [t177686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203625_ok]
  decide +kernel
def t177685 : CertTree := (.advance 4 6 t203624)
theorem t177685_ok : checkTreeNode 11 72 12 [3,6,1,0,8,4,0,5,11,2] [] [] t177685 = true := by
  dsimp only [t177685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203624_ok]
  decide +kernel
def t177684 : CertTree := (.advance 4 6 t203623)
theorem t177684_ok : checkTreeNode 11 72 12 [3,6,1,0,8,4,11,5,0,2] [] [] t177684 = true := by
  dsimp only [t177684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203623_ok]
  decide +kernel
def t177683 : CertTree := (.conflictDup 2 4 4 6)
theorem t177683_ok : checkTreeNode 11 72 12 [3,6,1,11,8,4,0,5,0,2] [] [] t177683 = true := by
  decide +kernel
def t177682 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177682_ok : checkTreeNode 11 72 12 [3,6,1,0,8,4,0,5,0,2] [11] [] t177682 = true := by
  decide +kernel
def t177681 : CertTree := (.dual 7 [(1,p 0x1e314818a3122082)] [])
theorem t177681_ok : checkTreeNode 11 72 12 [3,0,1,6,0,4,5,11,8,2] [] [] t177681 = true := by
  decide +kernel
def t177680 : CertTree := (.dual 10 [(1,p 0x54a41c520c21051a3082)] [])
theorem t177680_ok : checkTreeNode 11 72 12 [3,0,1,6,11,4,5,0,8,2] [] [] t177680 = true := by
  decide +kernel
def t177679 : CertTree := (.advance 1 3 t203622)
theorem t177679_ok : checkTreeNode 11 72 12 [3,11,1,6,0,4,5,0,8,2] [] [] t177679 = true := by
  dsimp only [t177679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203622_ok]
  decide +kernel
def t177678 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177678_ok : checkTreeNode 11 72 12 [3,0,1,6,0,4,5,0,8,2] [11] [] t177678 = true := by
  decide +kernel
def t177677 : CertTree := (.conflictDup 2 5 6 8)
theorem t177677_ok : checkTreeNode 11 72 12 [3,0,1,11,5,4,10,7,6,2] [] [] t177677 = true := by
  decide +kernel
def t177676 : CertTree := (.conflictDup 0 3 7 10)
theorem t177676_ok : checkTreeNode 11 72 12 [3,11,1,0,5,4,10,7,6,2] [] [] t177676 = true := by
  decide +kernel
def t177675 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t177675_ok : checkTreeNode 11 72 12 [3,0,1,0,5,4,10,7,6,2] [11] [] t177675 = true := by
  decide +kernel
def t177674 : CertTree := (.branch false t203618 [(3,t203619),(6,t203620),(8,t203621)])
theorem t177674_ok : checkTreeNode 11 72 12 [3,7,1,0,5,4,0,6,0,2] [] [] t177674 = true := by
  dsimp only [t177674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203618_ok,t203619_ok,t203620_ok,t203621_ok]
  decide +kernel
def t143570 : CertTree := (.advance 7 9 t177693)
theorem t143570_ok : checkTreeNode 11 72 11 [3,0,1,9,8,4,0,6,5,2] [] [] t143570 = true := by
  dsimp only [t143570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177693_ok]
  decide +kernel
def t143569 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143569_ok : checkTreeNode 11 72 11 [3,0,1,8,0,4,10,6,5,2] [] [] t143569 = true := by
  decide +kernel
def t143568 : CertTree := (.advance 7 9 t177692)
theorem t143568_ok : checkTreeNode 11 72 11 [3,0,1,8,10,4,0,6,5,2] [] [] t143568 = true := by
  dsimp only [t143568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177692_ok]
  decide +kernel
def t143567 : CertTree := (.conflictDup 0 2 7 10)
theorem t143567_ok : checkTreeNode 11 72 11 [3,10,1,8,0,4,0,6,5,2] [] [] t143567 = true := by
  decide +kernel
def t143566 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143566_ok : checkTreeNode 11 72 11 [3,0,1,8,0,4,0,6,5,2] [10] [] t143566 = true := by
  decide +kernel
def t143565 : CertTree := (.branch false t177688 [(1,t177689),(4,t177690),(7,t177691)])
theorem t143565_ok : checkTreeNode 11 72 11 [3,0,1,8,0,4,6,0,5,2] [] [] t143565 = true := by
  dsimp only [t143565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177688_ok,t177689_ok,t177690_ok,t177691_ok]
  decide +kernel
def t143564 : CertTree := (.advance 0 2 t177687)
theorem t143564_ok : checkTreeNode 11 72 11 [3,8,1,0,0,4,6,0,5,2] [] [] t143564 = true := by
  dsimp only [t143564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177687_ok]
  decide +kernel
def t143563 : CertTree := (.advance 0 2 t177686)
theorem t143563_ok : checkTreeNode 11 72 11 [3,8,1,0,6,4,0,0,5,2] [] [] t143563 = true := by
  dsimp only [t143563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177686_ok]
  decide +kernel
def t143562 : CertTree := (.branch false t177682 [(3,t177683),(6,t177684),(8,t177685)])
theorem t143562_ok : checkTreeNode 11 72 11 [3,6,1,0,8,4,0,5,0,2] [] [] t143562 = true := by
  dsimp only [t143562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177682_ok,t177683_ok,t177684_ok,t177685_ok]
  decide +kernel
def t143561 : CertTree := (.conflictDup 4 7 7 9)
theorem t143561_ok : checkTreeNode 11 72 11 [3,0,1,0,7,4,5,10,6,2] [] [] t143561 = true := by
  decide +kernel
def t143560 : CertTree := (.conflictDup 2 4 4 6)
theorem t143560_ok : checkTreeNode 11 72 11 [3,0,1,10,7,4,5,0,6,2] [] [] t143560 = true := by
  decide +kernel
def t143559 : CertTree := (.conflictDup 1 3 4 6)
theorem t143559_ok : checkTreeNode 11 72 11 [3,10,1,0,7,4,5,0,6,2] [] [] t143559 = true := by
  decide +kernel
def t143558 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143558_ok : checkTreeNode 11 72 11 [3,0,1,0,7,4,5,0,6,2] [10] [] t143558 = true := by
  decide +kernel
def t143557 : CertTree := (.branch false t177678 [(1,t177679),(4,t177680),(7,t177681)])
theorem t143557_ok : checkTreeNode 11 72 11 [3,0,1,6,0,4,5,0,8,2] [] [] t143557 = true := by
  dsimp only [t143557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177678_ok,t177679_ok,t177680_ok,t177681_ok]
  decide +kernel
def t143556 : CertTree := (.branch false t177675 [(1,t177676),(3,t177677)])
theorem t143556_ok : checkTreeNode 11 72 11 [3,0,1,0,5,4,10,7,6,2] [] [] t143556 = true := by
  dsimp only [t143556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177675_ok,t177676_ok,t177677_ok]
  decide +kernel
def t143555 : CertTree := (.conflictDup 3 5 7 10)
theorem t143555_ok : checkTreeNode 11 72 11 [3,0,1,10,5,4,0,7,6,2] [] [] t143555 = true := by
  decide +kernel
def t143554 : CertTree := (.conflictDup 0 2 7 9)
theorem t143554_ok : checkTreeNode 11 72 11 [3,10,1,0,5,4,0,7,6,2] [] [] t143554 = true := by
  decide +kernel
def t143553 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t143553_ok : checkTreeNode 11 72 11 [3,0,1,0,5,4,0,7,6,2] [10] [] t143553 = true := by
  decide +kernel
def t143552 : CertTree := (.conflictDup 4 7 7 9)
theorem t143552_ok : checkTreeNode 11 72 11 [3,0,1,0,5,4,7,10,6,2] [] [] t143552 = true := by
  decide +kernel
def t143551 : CertTree := (.conflictDup 2 4 5 7)
theorem t143551_ok : checkTreeNode 11 72 11 [3,0,1,10,5,4,7,0,6,2] [] [] t143551 = true := by
  decide +kernel
def t143550 : CertTree := (.conflictDup 1 3 5 7)
theorem t143550_ok : checkTreeNode 11 72 11 [3,10,1,0,5,4,7,0,6,2] [] [] t143550 = true := by
  decide +kernel
def t143549 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143549_ok : checkTreeNode 11 72 11 [3,0,1,0,5,4,7,0,6,2] [10] [] t143549 = true := by
  decide +kernel
def t143548 : CertTree := (.advance 0 3 t177674)
theorem t143548_ok : checkTreeNode 11 72 11 [3,7,1,0,5,4,0,6,0,2] [] [] t143548 = true := by
  dsimp only [t143548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177674_ok]
  decide +kernel
def t104187 : CertTree := (.conflictDup 5 7 7 10)
theorem t104187_ok : checkTreeNode 11 72 10 [3,0,1,0,8,4,9,6,5,2] [] [] t104187 = true := by
  decide +kernel
def t104186 : CertTree := (.advance 2 4 t143570)
theorem t104186_ok : checkTreeNode 11 72 10 [3,0,1,9,8,4,0,6,5,2] [] [] t104186 = true := by
  dsimp only [t104186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143570_ok]
  decide +kernel
def t104185 : CertTree := (.conflictDup 0 3 7 10)
theorem t104185_ok : checkTreeNode 11 72 10 [3,9,1,0,8,4,0,6,5,2] [] [] t104185 = true := by
  decide +kernel
def t104184 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104184_ok : checkTreeNode 11 72 10 [3,0,1,0,8,4,0,6,5,2] [9] [] t104184 = true := by
  decide +kernel
def t104183 : CertTree := (.branch false t143566 [(1,t143567),(4,t143568),(6,t143569)])
theorem t104183_ok : checkTreeNode 11 72 10 [3,0,1,8,0,4,0,6,5,2] [] [] t104183 = true := by
  dsimp only [t104183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143566_ok,t143567_ok,t143568_ok,t143569_ok]
  decide +kernel
def t104182 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104182_ok : checkTreeNode 11 72 10 [3,0,1,0,8,4,6,9,5,2] [] [] t104182 = true := by
  decide +kernel
def t104181 : CertTree := (.conflictDup 2 4 5 7)
theorem t104181_ok : checkTreeNode 11 72 10 [3,0,1,9,8,4,6,0,5,2] [] [] t104181 = true := by
  decide +kernel
def t104180 : CertTree := (.conflictDup 1 3 5 7)
theorem t104180_ok : checkTreeNode 11 72 10 [3,9,1,0,8,4,6,0,5,2] [] [] t104180 = true := by
  decide +kernel
def t104179 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104179_ok : checkTreeNode 11 72 10 [3,0,1,0,8,4,6,0,5,2] [9] [] t104179 = true := by
  decide +kernel
def t104178 : CertTree := (.advance 5 7 t143565)
theorem t104178_ok : checkTreeNode 11 72 10 [3,0,1,8,0,4,6,0,5,2] [] [] t104178 = true := by
  dsimp only [t104178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143565_ok]
  decide +kernel
def t104177 : CertTree := (.advance 5 7 t143564)
theorem t104177_ok : checkTreeNode 11 72 10 [3,8,1,0,0,4,6,0,5,2] [] [] t104177 = true := by
  dsimp only [t104177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143564_ok]
  decide +kernel
def t104176 : CertTree := (.conflictDup 5 7 7 9)
theorem t104176_ok : checkTreeNode 11 72 10 [3,0,1,0,6,4,9,8,5,2] [] [] t104176 = true := by
  decide +kernel
def t104175 : CertTree := (.conflictDup 3 5 7 10)
theorem t104175_ok : checkTreeNode 11 72 10 [3,0,1,9,6,4,0,8,5,2] [] [] t104175 = true := by
  decide +kernel
def t104174 : CertTree := (.conflictDup 0 3 7 9)
theorem t104174_ok : checkTreeNode 11 72 10 [3,9,1,0,6,4,0,8,5,2] [] [] t104174 = true := by
  decide +kernel
def t104173 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104173_ok : checkTreeNode 11 72 10 [3,0,1,0,6,4,0,8,5,2] [9] [] t104173 = true := by
  decide +kernel
def t104172 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104172_ok : checkTreeNode 11 72 10 [3,0,1,0,6,4,8,9,5,2] [] [] t104172 = true := by
  decide +kernel
def t104171 : CertTree := (.conflictDup 2 4 4 6)
theorem t104171_ok : checkTreeNode 11 72 10 [3,0,1,9,6,4,8,0,5,2] [] [] t104171 = true := by
  decide +kernel
def t104170 : CertTree := (.conflictDup 0 2 5 7)
theorem t104170_ok : checkTreeNode 11 72 10 [3,9,1,0,6,4,8,0,5,2] [] [] t104170 = true := by
  decide +kernel
def t104169 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104169_ok : checkTreeNode 11 72 10 [3,0,1,0,6,4,8,0,5,2] [9] [] t104169 = true := by
  decide +kernel
def t104168 : CertTree := (.advance 4 6 t143563)
theorem t104168_ok : checkTreeNode 11 72 10 [3,8,1,0,6,4,0,0,5,2] [] [] t104168 = true := by
  dsimp only [t104168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143563_ok]
  decide +kernel
def t104167 : CertTree := (.conflictDup 5 7 7 9)
theorem t104167_ok : checkTreeNode 11 72 10 [3,0,1,6,0,4,9,5,8,2] [] [] t104167 = true := by
  decide +kernel
def t104166 : CertTree := (.conflictDup 3 5 7 10)
theorem t104166_ok : checkTreeNode 11 72 10 [3,0,1,6,9,4,0,5,8,2] [] [] t104166 = true := by
  decide +kernel
def t104165 : CertTree := (.conflictDup 1 3 8 10)
theorem t104165_ok : checkTreeNode 11 72 10 [3,9,1,6,0,4,0,5,8,2] [] [] t104165 = true := by
  decide +kernel
def t104164 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104164_ok : checkTreeNode 11 72 10 [3,0,1,6,0,4,0,5,8,2] [9] [] t104164 = true := by
  decide +kernel
def t104163 : CertTree := (.advance 0 3 t143562)
theorem t104163_ok : checkTreeNode 11 72 10 [3,6,1,0,8,4,0,5,0,2] [] [] t104163 = true := by
  dsimp only [t104163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143562_ok]
  decide +kernel
def t104162 : CertTree := (.branch false t143558 [(1,t143559),(3,t143560),(7,t143561)])
theorem t104162_ok : checkTreeNode 11 72 10 [3,0,1,0,7,4,5,0,6,2] [] [] t104162 = true := by
  dsimp only [t104162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143558_ok,t143559_ok,t143560_ok,t143561_ok]
  decide +kernel
def t104161 : CertTree := (.advance 8 10 t143557)
theorem t104161_ok : checkTreeNode 11 72 10 [3,0,1,6,0,4,5,0,8,2] [] [] t104161 = true := by
  dsimp only [t104161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143557_ok]
  decide +kernel
def t104160 : CertTree := (.branch false t143553 [(1,t143554),(3,t143555),(6,t143556)])
theorem t104160_ok : checkTreeNode 11 72 10 [3,0,1,0,5,4,0,7,6,2] [] [] t104160 = true := by
  dsimp only [t104160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143553_ok,t143554_ok,t143555_ok,t143556_ok]
  decide +kernel
def t104159 : CertTree := (.branch false t143549 [(1,t143550),(3,t143551),(7,t143552)])
theorem t104159_ok : checkTreeNode 11 72 10 [3,0,1,0,5,4,7,0,6,2] [] [] t104159 = true := by
  dsimp only [t104159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143549_ok,t143550_ok,t143551_ok,t143552_ok]
  decide +kernel
def t104158 : CertTree := (.advance 0 2 t143548)
theorem t104158_ok : checkTreeNode 11 72 10 [3,7,1,0,5,4,0,6,0,2] [] [] t104158 = true := by
  dsimp only [t104158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143548_ok]
  decide +kernel
def t65164 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65164_ok : checkTreeNode 11 72 9 [3,0,1,0,0,4,8,6,5,2] [] [] t65164 = true := by
  decide +kernel
def t65163 : CertTree := (.branch false t104184 [(1,t104185),(3,t104186),(6,t104187)])
theorem t65163_ok : checkTreeNode 11 72 9 [3,0,1,0,8,4,0,6,5,2] [] [] t65163 = true := by
  dsimp only [t65163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104184_ok,t104185_ok,t104186_ok,t104187_ok]
  decide +kernel
def t65162 : CertTree := (.advance 2 4 t104183)
theorem t65162_ok : checkTreeNode 11 72 9 [3,0,1,8,0,4,0,6,5,2] [] [] t65162 = true := by
  dsimp only [t65162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104183_ok]
  decide +kernel
def t65161 : CertTree := (.conflictDup 0 2 7 9)
theorem t65161_ok : checkTreeNode 11 72 9 [3,8,1,0,0,4,0,6,5,2] [] [] t65161 = true := by
  decide +kernel
def t65160 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65160_ok : checkTreeNode 11 72 9 [3,0,1,0,0,4,0,6,5,2] [8] [] t65160 = true := by
  decide +kernel
def t65159 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65159_ok : checkTreeNode 11 72 9 [3,0,1,0,0,4,6,8,5,2] [] [] t65159 = true := by
  decide +kernel
def t65158 : CertTree := (.branch false t104179 [(1,t104180),(3,t104181),(7,t104182)])
theorem t65158_ok : checkTreeNode 11 72 9 [3,0,1,0,8,4,6,0,5,2] [] [] t65158 = true := by
  dsimp only [t65158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104179_ok,t104180_ok,t104181_ok,t104182_ok]
  decide +kernel
def t65157 : CertTree := (.advance 2 4 t104178)
theorem t65157_ok : checkTreeNode 11 72 9 [3,0,1,8,0,4,6,0,5,2] [] [] t65157 = true := by
  dsimp only [t65157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104178_ok]
  decide +kernel
def t65156 : CertTree := (.advance 1 3 t104177)
theorem t65156_ok : checkTreeNode 11 72 9 [3,8,1,0,0,4,6,0,5,2] [] [] t65156 = true := by
  dsimp only [t65156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104177_ok]
  decide +kernel
def t65155 : CertTree := (.dual 10005 [(556,p 0x54a41c520c44f1c831a2082),(1111,p 0x4c841c420c3c91083121882)] [])
theorem t65155_ok : checkTreeNode 11 72 9 [3,0,1,0,0,4,6,0,5,2] [8] [] t65155 = true := by
  decide +kernel
def t65154 : CertTree := (.branch false t104173 [(1,t104174),(3,t104175),(6,t104176)])
theorem t65154_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,0,8,5,2] [] [] t65154 = true := by
  dsimp only [t65154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104173_ok,t104174_ok,t104175_ok,t104176_ok]
  decide +kernel
def t65153 : CertTree := (.branch false t104169 [(1,t104170),(3,t104171),(7,t104172)])
theorem t65153_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,8,0,5,2] [] [] t65153 = true := by
  dsimp only [t65153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104169_ok,t104170_ok,t104171_ok,t104172_ok]
  decide +kernel
def t65152 : CertTree := (.dual 9999 [(625,p 0x2aa94730939439c81ce31a3082),(937,p 0x54f1ce60e1882)] [])
theorem t65152_ok : checkTreeNode 11 72 9 [3,0,1,8,6,4,0,0,5,2] [] [] t65152 = true := by
  decide +kernel
def t65151 : CertTree := (.advance 1 3 t104168)
theorem t65151_ok : checkTreeNode 11 72 9 [3,8,1,0,6,4,0,0,5,2] [] [] t65151 = true := by
  dsimp only [t65151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104168_ok]
  decide +kernel
def t65150 : CertTree := (.dual 13 [(1,p 0x55528e610728f1883162882),(1,p 0xa9e39cc14840e1882)] [])
theorem t65150_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,0,0,5,2] [8] [] t65150 = true := by
  decide +kernel
def t65149 : CertTree := (.conflictDup 5 7 7 9)
theorem t65149_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,8,5,7,2] [] [] t65149 = true := by
  decide +kernel
def t65148 : CertTree := (.conflictDup 2 4 8 10)
theorem t65148_ok : checkTreeNode 11 72 9 [3,0,1,8,6,4,0,5,7,2] [] [] t65148 = true := by
  decide +kernel
def t65147 : CertTree := (.conflictDup 1 3 8 10)
theorem t65147_ok : checkTreeNode 11 72 9 [3,8,1,0,6,4,0,5,7,2] [] [] t65147 = true := by
  decide +kernel
def t65146 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65146_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,0,5,7,2] [8] [] t65146 = true := by
  decide +kernel
def t65145 : CertTree := (.branch false t104164 [(1,t104165),(4,t104166),(6,t104167)])
theorem t65145_ok : checkTreeNode 11 72 9 [3,0,1,6,0,4,0,5,8,2] [] [] t65145 = true := by
  dsimp only [t65145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104164_ok,t104165_ok,t104166_ok,t104167_ok]
  decide +kernel
def t65144 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e25261e314818a3122082),(556,p 0x1529281a294814a3122082)] [])
theorem t65144_ok : checkTreeNode 11 72 9 [3,0,1,6,0,4,8,5,0,2] [] [] t65144 = true := by
  decide +kernel
def t65143 : CertTree := (.dual 16 [(2,p 0x1529282a41cc1ce5122082),(1,p 0xa94940f1ce60e1882)] [])
theorem t65143_ok : checkTreeNode 11 72 9 [3,0,1,6,8,4,0,5,0,2] [] [] t65143 = true := by
  decide +kernel
def t65142 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65142_ok : checkTreeNode 11 72 9 [3,8,1,6,0,4,0,5,0,2] [] [] t65142 = true := by
  decide +kernel
def t65141 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t65141_ok : checkTreeNode 11 72 9 [3,0,1,6,0,4,0,5,0,2] [8] [] t65141 = true := by
  decide +kernel
def t65140 : CertTree := (.conflictDup 0 3 8 10)
theorem t65140_ok : checkTreeNode 11 72 9 [3,6,1,0,0,4,0,5,8,2] [] [] t65140 = true := by
  decide +kernel
def t65139 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t65139_ok : checkTreeNode 11 72 9 [3,6,1,0,0,4,8,5,0,2] [] [] t65139 = true := by
  decide +kernel
def t65138 : CertTree := (.advance 0 2 t104163)
theorem t65138_ok : checkTreeNode 11 72 9 [3,6,1,0,8,4,0,5,0,2] [] [] t65138 = true := by
  dsimp only [t65138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104163_ok]
  decide +kernel
def t65137 : CertTree := (.conflictDup 0 2 2 4)
theorem t65137_ok : checkTreeNode 11 72 9 [3,6,1,8,0,4,0,5,0,2] [] [] t65137 = true := by
  decide +kernel
def t65136 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65136_ok : checkTreeNode 11 72 9 [3,6,1,0,0,4,0,5,0,2] [8] [] t65136 = true := by
  decide +kernel
def t65135 : CertTree := (.advance 5 7 t104162)
theorem t65135_ok : checkTreeNode 11 72 9 [3,0,1,0,7,4,5,0,6,2] [] [] t65135 = true := by
  dsimp only [t65135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104162_ok]
  decide +kernel
def t65134 : CertTree := (.advance 5 7 t104161)
theorem t65134_ok : checkTreeNode 11 72 9 [3,0,1,6,0,4,5,0,8,2] [] [] t65134 = true := by
  dsimp only [t65134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104161_ok]
  decide +kernel
def t65133 : CertTree := (.dual 10003 [(102,p 0x54a4a0524e292622394818a3162882),(1225,p 0x54a4a0524e25261e314818a3122082),(306,p 0x525214a5122082)] [])
theorem t65133_ok : checkTreeNode 11 72 9 [3,0,1,6,0,4,5,8,0,2] [] [] t65133 = true := by
  decide +kernel
def t65132 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t65132_ok : checkTreeNode 11 72 9 [3,0,1,6,8,4,5,0,0,2] [] [] t65132 = true := by
  decide +kernel
def t65131 : CertTree := (.conflictDup 1 3 5 7)
theorem t65131_ok : checkTreeNode 11 72 9 [3,8,1,6,0,4,5,0,0,2] [] [] t65131 = true := by
  decide +kernel
def t65130 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t65130_ok : checkTreeNode 11 72 9 [3,0,1,6,0,4,5,0,0,2] [8] [] t65130 = true := by
  decide +kernel
def t65129 : CertTree := (.advance 4 6 t104160)
theorem t65129_ok : checkTreeNode 11 72 9 [3,0,1,0,5,4,0,7,6,2] [] [] t65129 = true := by
  dsimp only [t65129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104160_ok]
  decide +kernel
def t65128 : CertTree := (.advance 4 6 t104159)
theorem t65128_ok : checkTreeNode 11 72 9 [3,0,1,0,5,4,7,0,6,2] [] [] t65128 = true := by
  dsimp only [t65128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104159_ok]
  decide +kernel
def t65127 : CertTree := (.advance 4 6 t104158)
theorem t65127_ok : checkTreeNode 11 72 9 [3,7,1,0,5,4,0,6,0,2] [] [] t65127 = true := by
  dsimp only [t65127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104158_ok]
  decide +kernel
def t34179 : CertTree := (.branch false t65160 [(1,t65161),(3,t65162),(4,t65163),(6,t65164)])
theorem t34179_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,0,6,5,2] [] [] t34179 = true := by
  dsimp only [t34179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65160_ok,t65161_ok,t65162_ok,t65163_ok,t65164_ok]
  decide +kernel
def t34178 : CertTree := (.branch false t65155 [(1,t65156),(3,t65157),(4,t65158),(7,t65159)])
theorem t34178_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,6,0,5,2] [] [] t34178 = true := by
  dsimp only [t34178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65155_ok,t65156_ok,t65157_ok,t65158_ok,t65159_ok]
  decide +kernel
def t34177 : CertTree := (.branch false t65150 [(1,t65151),(3,t65152),(6,t65153),(7,t65154)])
theorem t34177_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,0,0,5,2] [] [] t34177 = true := by
  dsimp only [t34177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65150_ok,t65151_ok,t65152_ok,t65153_ok,t65154_ok]
  decide +kernel
def t34176 : CertTree := (.conflictDup 5 7 7 9)
theorem t34176_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,7,5,6,2] [] [] t34176 = true := by
  decide +kernel
def t34175 : CertTree := (.conflictDup 4 6 7 9)
theorem t34175_ok : checkTreeNode 11 72 8 [3,0,1,0,7,4,0,5,6,2] [] [] t34175 = true := by
  decide +kernel
def t34174 : CertTree := (.conflictDup 2 4 8 10)
theorem t34174_ok : checkTreeNode 11 72 8 [3,0,1,7,0,4,0,5,6,2] [] [] t34174 = true := by
  decide +kernel
def t34173 : CertTree := (.conflictDup 1 3 8 10)
theorem t34173_ok : checkTreeNode 11 72 8 [3,7,1,0,0,4,0,5,6,2] [] [] t34173 = true := by
  decide +kernel
def t34172 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34172_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,0,5,6,2] [7] [] t34172 = true := by
  decide +kernel
def t34171 : CertTree := (.dual 9 [(1,p 0x3cb1483121882),(1,p 0x34b14830e1882)] [])
theorem t34171_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,6,5,7,2] [] [] t34171 = true := by
  decide +kernel
def t34170 : CertTree := (.conflictDup 4 6 6 8)
theorem t34170_ok : checkTreeNode 11 72 8 [3,0,1,0,7,4,6,5,0,2] [] [] t34170 = true := by
  decide +kernel
def t34169 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t34169_ok : checkTreeNode 11 72 8 [3,0,1,7,0,4,6,5,0,2] [] [] t34169 = true := by
  decide +kernel
def t34168 : CertTree := (.conflictDup 0 3 6 8)
theorem t34168_ok : checkTreeNode 11 72 8 [3,7,1,0,0,4,6,5,0,2] [] [] t34168 = true := by
  decide +kernel
def t34167 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t34167_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,6,5,0,2] [7] [] t34167 = true := by
  decide +kernel
def t34166 : CertTree := (.branch false t65146 [(1,t65147),(3,t65148),(6,t65149)])
theorem t34166_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,0,5,7,2] [] [] t34166 = true := by
  dsimp only [t34166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65146_ok,t65147_ok,t65148_ok,t65149_ok]
  decide +kernel
def t34165 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34165_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,7,5,0,2] [] [] t34165 = true := by
  decide +kernel
def t34164 : CertTree := (.dual 10005 [(556,p 0x2a525054a39851ca1ce41a3082),(555,p 0x1529281e39cc1ce50e1882),(556,p 0xa94940f1ce60e1882)] [])
theorem t34164_ok : checkTreeNode 11 72 8 [3,0,1,7,6,4,0,5,0,2] [] [] t34164 = true := by
  decide +kernel
def t34163 : CertTree := (.conflictDup 0 2 4 6)
theorem t34163_ok : checkTreeNode 11 72 8 [3,7,1,0,6,4,0,5,0,2] [] [] t34163 = true := by
  decide +kernel
def t34162 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34162_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,0,5,0,2] [7] [] t34162 = true := by
  decide +kernel
def t34161 : CertTree := (.branch false t65141 [(1,t65142),(4,t65143),(6,t65144),(8,t65145)])
theorem t34161_ok : checkTreeNode 11 72 8 [3,0,1,6,0,4,0,5,0,2] [] [] t34161 = true := by
  dsimp only [t34161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65141_ok,t65142_ok,t65143_ok,t65144_ok,t65145_ok]
  decide +kernel
def t34160 : CertTree := (.branch false t65136 [(3,t65137),(4,t65138),(6,t65139),(8,t65140)])
theorem t34160_ok : checkTreeNode 11 72 8 [3,6,1,0,0,4,0,5,0,2] [] [] t34160 = true := by
  dsimp only [t34160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65136_ok,t65137_ok,t65138_ok,t65139_ok,t65140_ok]
  decide +kernel
def t34159 : CertTree := (.dual 9 [(1,p 0x3cb1483121882),(1,p 0x34b14830e1882)] [])
theorem t34159_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,5,7,6,2] [] [] t34159 = true := by
  decide +kernel
def t34158 : CertTree := (.advance 8 10 t65135)
theorem t34158_ok : checkTreeNode 11 72 8 [3,0,1,0,7,4,5,0,6,2] [] [] t34158 = true := by
  dsimp only [t34158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65135_ok]
  decide +kernel
def t34157 : CertTree := (.conflictDup 2 4 8 10)
theorem t34157_ok : checkTreeNode 11 72 8 [3,0,1,7,0,4,5,0,6,2] [] [] t34157 = true := by
  decide +kernel
def t34156 : CertTree := (.conflictDup 1 3 8 10)
theorem t34156_ok : checkTreeNode 11 72 8 [3,7,1,0,0,4,5,0,6,2] [] [] t34156 = true := by
  decide +kernel
def t34155 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t34155_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,5,0,6,2] [7] [] t34155 = true := by
  decide +kernel
def t34154 : CertTree := (.conflictDup 5 7 8 10)
theorem t34154_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,5,6,7,2] [] [] t34154 = true := by
  decide +kernel
def t34153 : CertTree := (.conflictDup 4 6 6 8)
theorem t34153_ok : checkTreeNode 11 72 8 [3,0,1,0,7,4,5,6,0,2] [] [] t34153 = true := by
  decide +kernel
def t34152 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t34152_ok : checkTreeNode 11 72 8 [3,0,1,7,0,4,5,6,0,2] [] [] t34152 = true := by
  decide +kernel
def t34151 : CertTree := (.conflictDup 0 3 6 8)
theorem t34151_ok : checkTreeNode 11 72 8 [3,7,1,0,0,4,5,6,0,2] [] [] t34151 = true := by
  decide +kernel
def t34150 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t34150_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,5,6,0,2] [7] [] t34150 = true := by
  decide +kernel
def t34149 : CertTree := (.conflictDup 5 7 8 10)
theorem t34149_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,5,0,7,2] [] [] t34149 = true := by
  decide +kernel
def t34148 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34148_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,5,7,0,2] [] [] t34148 = true := by
  decide +kernel
def t34147 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t34147_ok : checkTreeNode 11 72 8 [3,0,1,7,6,4,5,0,0,2] [] [] t34147 = true := by
  decide +kernel
def t34146 : CertTree := (.conflictDup 0 2 4 6)
theorem t34146_ok : checkTreeNode 11 72 8 [3,7,1,0,6,4,5,0,0,2] [] [] t34146 = true := by
  decide +kernel
def t34145 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34145_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,5,0,0,2] [7] [] t34145 = true := by
  decide +kernel
def t34144 : CertTree := (.branch false t65130 [(1,t65131),(4,t65132),(7,t65133),(8,t65134)])
theorem t34144_ok : checkTreeNode 11 72 8 [3,0,1,6,0,4,5,0,0,2] [] [] t34144 = true := by
  dsimp only [t34144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65130_ok,t65131_ok,t65132_ok,t65133_ok,t65134_ok]
  decide +kernel
def t34143 : CertTree := (.advance 8 10 t65129)
theorem t34143_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,0,7,6,2] [] [] t34143 = true := by
  dsimp only [t34143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65129_ok]
  decide +kernel
def t34142 : CertTree := (.advance 8 10 t65128)
theorem t34142_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,7,0,6,2] [] [] t34142 = true := by
  dsimp only [t34142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65128_ok]
  decide +kernel
def t34141 : CertTree := (.conflictDup 2 4 8 10)
theorem t34141_ok : checkTreeNode 11 72 8 [3,0,1,7,5,4,0,0,6,2] [] [] t34141 = true := by
  decide +kernel
def t34140 : CertTree := (.conflictDup 1 3 8 10)
theorem t34140_ok : checkTreeNode 11 72 8 [3,7,1,0,5,4,0,0,6,2] [] [] t34140 = true := by
  decide +kernel
def t34139 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t34139_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,0,0,6,2] [7] [] t34139 = true := by
  decide +kernel
def t34138 : CertTree := (.conflictDup 4 6 8 10)
theorem t34138_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,0,6,7,2] [] [] t34138 = true := by
  decide +kernel
def t34137 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34137_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,7,6,0,2] [] [] t34137 = true := by
  decide +kernel
def t34136 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34136_ok : checkTreeNode 11 72 8 [3,0,1,7,5,4,0,6,0,2] [] [] t34136 = true := by
  decide +kernel
def t34135 : CertTree := (.advance 1 3 t65127)
theorem t34135_ok : checkTreeNode 11 72 8 [3,7,1,0,5,4,0,6,0,2] [] [] t34135 = true := by
  dsimp only [t34135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65127_ok]
  decide +kernel
def t34134 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34134_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,0,6,0,2] [7] [] t34134 = true := by
  decide +kernel
def t34133 : CertTree := (.conflictDup 4 6 8 10)
theorem t34133_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,6,0,7,2] [] [] t34133 = true := by
  decide +kernel
def t34132 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34132_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,6,7,0,2] [] [] t34132 = true := by
  decide +kernel
def t34131 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t34131_ok : checkTreeNode 11 72 8 [3,0,1,7,5,4,6,0,0,2] [] [] t34131 = true := by
  decide +kernel
def t34130 : CertTree := (.conflictDup 0 2 5 7)
theorem t34130_ok : checkTreeNode 11 72 8 [3,7,1,0,5,4,6,0,0,2] [] [] t34130 = true := by
  decide +kernel
def t34129 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34129_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,6,0,0,2] [7] [] t34129 = true := by
  decide +kernel
def t15137 : CertTree := (.advance 8 10 t34179)
theorem t15137_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,6,5,2] [] [] t15137 = true := by
  dsimp only [t15137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34179_ok]
  decide +kernel
def t15136 : CertTree := (.advance 8 10 t34178)
theorem t15136_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,6,0,5,2] [] [] t15136 = true := by
  dsimp only [t15136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34178_ok]
  decide +kernel
def t15135 : CertTree := (.advance 8 10 t34177)
theorem t15135_ok : checkTreeNode 11 72 7 [3,0,1,0,6,4,0,0,5,2] [] [] t15135 = true := by
  dsimp only [t15135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34177_ok]
  decide +kernel
def t15134 : CertTree := (.conflictDup 2 4 8 10)
theorem t15134_ok : checkTreeNode 11 72 7 [3,0,1,6,0,4,0,0,5,2] [] [] t15134 = true := by
  decide +kernel
def t15133 : CertTree := (.conflictDup 1 3 8 10)
theorem t15133_ok : checkTreeNode 11 72 7 [3,6,1,0,0,4,0,0,5,2] [] [] t15133 = true := by
  decide +kernel
def t15132 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t15132_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,0,5,2] [6] [] t15132 = true := by
  decide +kernel
def t15131 : CertTree := (.branch false t34172 [(1,t34173),(3,t34174),(4,t34175),(6,t34176)])
theorem t15131_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,5,6,2] [] [] t15131 = true := by
  dsimp only [t15131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34172_ok,t34173_ok,t34174_ok,t34175_ok,t34176_ok]
  decide +kernel
def t15130 : CertTree := (.branch false t34167 [(1,t34168),(3,t34169),(4,t34170),(8,t34171)])
theorem t15130_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,6,5,0,2] [] [] t15130 = true := by
  dsimp only [t15130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34167_ok,t34168_ok,t34169_ok,t34170_ok,t34171_ok]
  decide +kernel
def t15129 : CertTree := (.branch false t34162 [(1,t34163),(3,t34164),(6,t34165),(8,t34166)])
theorem t15129_ok : checkTreeNode 11 72 7 [3,0,1,0,6,4,0,5,0,2] [] [] t15129 = true := by
  dsimp only [t15129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34162_ok,t34163_ok,t34164_ok,t34165_ok,t34166_ok]
  decide +kernel
def t15128 : CertTree := (.advance 2 4 t34161)
theorem t15128_ok : checkTreeNode 11 72 7 [3,0,1,6,0,4,0,5,0,2] [] [] t15128 = true := by
  dsimp only [t15128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34161_ok]
  decide +kernel
def t15127 : CertTree := (.advance 1 3 t34160)
theorem t15127_ok : checkTreeNode 11 72 7 [3,6,1,0,0,4,0,5,0,2] [] [] t15127 = true := by
  dsimp only [t15127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34160_ok]
  decide +kernel
def t15126 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t15126_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,5,0,2] [6] [] t15126 = true := by
  decide +kernel
def t15125 : CertTree := (.branch false t34155 [(1,t34156),(3,t34157),(4,t34158),(7,t34159)])
theorem t15125_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,5,0,6,2] [] [] t15125 = true := by
  dsimp only [t15125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34155_ok,t34156_ok,t34157_ok,t34158_ok,t34159_ok]
  decide +kernel
def t15124 : CertTree := (.branch false t34150 [(1,t34151),(3,t34152),(4,t34153),(8,t34154)])
theorem t15124_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,5,6,0,2] [] [] t15124 = true := by
  dsimp only [t15124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34150_ok,t34151_ok,t34152_ok,t34153_ok,t34154_ok]
  decide +kernel
def t15123 : CertTree := (.branch false t34145 [(1,t34146),(3,t34147),(7,t34148),(8,t34149)])
theorem t15123_ok : checkTreeNode 11 72 7 [3,0,1,0,6,4,5,0,0,2] [] [] t15123 = true := by
  dsimp only [t15123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34145_ok,t34146_ok,t34147_ok,t34148_ok,t34149_ok]
  decide +kernel
def t15122 : CertTree := (.advance 2 4 t34144)
theorem t15122_ok : checkTreeNode 11 72 7 [3,0,1,6,0,4,5,0,0,2] [] [] t15122 = true := by
  dsimp only [t15122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34144_ok]
  decide +kernel
def t15121 : CertTree := (.conflictDup 0 2 5 7)
theorem t15121_ok : checkTreeNode 11 72 7 [3,6,1,0,0,4,5,0,0,2] [] [] t15121 = true := by
  decide +kernel
def t15120 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t15120_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,5,0,0,2] [6] [] t15120 = true := by
  decide +kernel
def t15119 : CertTree := (.branch false t34139 [(1,t34140),(3,t34141),(6,t34142),(7,t34143)])
theorem t15119_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,0,6,2] [] [] t15119 = true := by
  dsimp only [t15119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34139_ok,t34140_ok,t34141_ok,t34142_ok,t34143_ok]
  decide +kernel
def t15118 : CertTree := (.branch false t34134 [(1,t34135),(3,t34136),(6,t34137),(8,t34138)])
theorem t15118_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,6,0,2] [] [] t15118 = true := by
  dsimp only [t15118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34134_ok,t34135_ok,t34136_ok,t34137_ok,t34138_ok]
  decide +kernel
def t15117 : CertTree := (.branch false t34129 [(1,t34130),(3,t34131),(7,t34132),(8,t34133)])
theorem t15117_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,6,0,0,2] [] [] t15117 = true := by
  dsimp only [t15117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34129_ok,t34130_ok,t34131_ok,t34132_ok,t34133_ok]
  decide +kernel
def t15116 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t15116_ok : checkTreeNode 11 72 7 [3,0,1,6,5,4,0,0,0,2] [] [] t15116 = true := by
  decide +kernel
def t15115 : CertTree := (.conflictDup 0 2 4 6)
theorem t15115_ok : checkTreeNode 11 72 7 [3,6,1,0,5,4,0,0,0,2] [] [] t15115 = true := by
  decide +kernel
def t15114 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t15114_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,0,0,2] [6] [] t15114 = true := by
  decide +kernel
def t5151 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t5151_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,4,0,0,2] [5] [] t5151 = true := by
  decide +kernel
def t5150 : CertTree := (.branch false t15132 [(1,t15133),(3,t15134),(4,t15135),(6,t15136),(7,t15137)])
theorem t5150_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,0,5,2] [] [] t5150 = true := by
  dsimp only [t5150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15132_ok,t15133_ok,t15134_ok,t15135_ok,t15136_ok,t15137_ok]
  decide +kernel
def t5149 : CertTree := (.branch false t15126 [(1,t15127),(3,t15128),(4,t15129),(6,t15130),(8,t15131)])
theorem t5149_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,5,0,2] [] [] t5149 = true := by
  dsimp only [t5149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15126_ok,t15127_ok,t15128_ok,t15129_ok,t15130_ok,t15131_ok]
  decide +kernel
def t5148 : CertTree := (.branch false t15120 [(1,t15121),(3,t15122),(4,t15123),(7,t15124),(8,t15125)])
theorem t5148_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,5,0,0,2] [] [] t5148 = true := by
  dsimp only [t5148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15120_ok,t15121_ok,t15122_ok,t15123_ok,t15124_ok,t15125_ok]
  decide +kernel
def t5147 : CertTree := (.branch false t15114 [(1,t15115),(3,t15116),(6,t15117),(7,t15118),(8,t15119)])
theorem t5147_ok : checkTreeNode 11 72 6 [3,0,1,0,5,4,0,0,0,2] [] [] t5147 = true := by
  dsimp only [t5147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15114_ok,t15115_ok,t15116_ok,t15117_ok,t15118_ok,t15119_ok]
  decide +kernel
end Pure11L72
