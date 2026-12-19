import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230181 : CertTree := (.conflictDup 1 3 7 10)
theorem t230181_ok : checkTreeNode 11 72 18 [4,1,17,7,9,11,3,10,2,6] [] [] t230181 = true := by
  decide +kernel
def t230180 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230180_ok : checkTreeNode 11 72 18 [4,1,0,7,9,11,3,10,2,6] [17] [] t230180 = true := by
  decide +kernel
def t229487 : CertTree := (.branch false t230180 [(2,t230181)])
theorem t229487_ok : checkTreeNode 11 72 17 [4,1,0,7,9,11,3,10,2,6] [] [] t229487 = true := by
  dsimp only [t229487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230180_ok,t230181_ok]
  decide +kernel
def t227713 : CertTree := (.advance 3 5 t229487)
theorem t227713_ok : checkTreeNode 11 72 16 [4,1,0,7,9,11,3,10,2,6] [] [] t227713 = true := by
  dsimp only [t227713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229487_ok]
  decide +kernel
def t224350 : CertTree := (.conflictDup 4 6 7 9)
theorem t224350_ok : checkTreeNode 11 72 15 [4,1,12,11,9,7,3,14,2,6] [] [] t224350 = true := by
  decide +kernel
def t224349 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224349_ok : checkTreeNode 11 72 15 [4,1,12,11,9,7,3,0,2,6] [14] [] t224349 = true := by
  decide +kernel
def t224348 : CertTree := (.conflictDup 4 6 7 9)
theorem t224348_ok : checkTreeNode 11 72 15 [4,1,10,13,7,9,3,14,2,6] [] [] t224348 = true := by
  decide +kernel
def t224347 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224347_ok : checkTreeNode 11 72 15 [4,1,10,13,7,9,3,0,2,6] [14] [] t224347 = true := by
  decide +kernel
def t224346 : CertTree := (.advance 6 9 t227713)
theorem t224346_ok : checkTreeNode 11 72 15 [4,1,0,7,9,11,3,10,2,6] [] [] t224346 = true := by
  dsimp only [t224346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227713_ok]
  decide +kernel
def t216639 : CertTree := (.branch false t224349 [(7,t224350)])
theorem t216639_ok : checkTreeNode 11 72 14 [4,1,12,11,9,7,3,0,2,6] [] [] t216639 = true := by
  dsimp only [t216639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224349_ok,t224350_ok]
  decide +kernel
def t216638 : CertTree := (.conflictDup 1 4 7 10)
theorem t216638_ok : checkTreeNode 11 72 14 [4,1,11,9,0,7,3,13,2,6] [] [] t216638 = true := by
  decide +kernel
def t216637 : CertTree := (.conflictDup 2 4 4 6)
theorem t216637_ok : checkTreeNode 11 72 14 [4,1,11,9,13,7,3,0,2,6] [] [] t216637 = true := by
  decide +kernel
def t216636 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216636_ok : checkTreeNode 11 72 14 [4,1,11,9,0,7,3,0,2,6] [13] [] t216636 = true := by
  decide +kernel
def t216635 : CertTree := (.conflictDup 0 3 7 9)
theorem t216635_ok : checkTreeNode 11 72 14 [4,1,10,0,7,9,3,13,2,6] [] [] t216635 = true := by
  decide +kernel
def t216634 : CertTree := (.branch false t224347 [(7,t224348)])
theorem t216634_ok : checkTreeNode 11 72 14 [4,1,10,13,7,9,3,0,2,6] [] [] t216634 = true := by
  dsimp only [t216634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224347_ok,t224348_ok]
  decide +kernel
def t216633 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t216633_ok : checkTreeNode 11 72 14 [4,1,10,0,7,9,3,0,2,6] [13] [] t216633 = true := by
  decide +kernel
def t216632 : CertTree := (.conflictDup 1 4 7 10)
theorem t216632_ok : checkTreeNode 11 72 14 [4,1,9,11,7,12,3,13,2,6] [] [] t216632 = true := by
  decide +kernel
def t216631 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216631_ok : checkTreeNode 11 72 14 [4,1,9,11,7,12,3,0,2,6] [13] [] t216631 = true := by
  decide +kernel
def t216630 : CertTree := (.conflictDup 0 3 7 9)
theorem t216630_ok : checkTreeNode 11 72 14 [4,1,10,7,0,9,3,13,2,6] [] [] t216630 = true := by
  decide +kernel
def t216629 : CertTree := (.conflictDup 0 4 4 6)
theorem t216629_ok : checkTreeNode 11 72 14 [4,1,10,7,13,9,3,0,2,6] [] [] t216629 = true := by
  decide +kernel
def t216628 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216628_ok : checkTreeNode 11 72 14 [4,1,10,7,0,9,3,0,2,6] [13] [] t216628 = true := by
  decide +kernel
def t216627 : CertTree := (.advance 5 7 t224346)
theorem t216627_ok : checkTreeNode 11 72 14 [4,1,0,7,9,11,3,10,2,6] [] [] t216627 = true := by
  dsimp only [t216627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224346_ok]
  decide +kernel
def t216626 : CertTree := (.conflictDup 0 4 7 10)
theorem t216626_ok : checkTreeNode 11 72 14 [4,1,9,7,11,12,3,13,2,6] [] [] t216626 = true := by
  decide +kernel
def t216625 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216625_ok : checkTreeNode 11 72 14 [4,1,9,7,11,12,3,0,2,6] [13] [] t216625 = true := by
  decide +kernel
def t200694 : CertTree := (.conflictDup 3 5 7 10)
theorem t200694_ok : checkTreeNode 11 72 13 [4,1,0,11,9,7,3,12,2,6] [] [] t200694 = true := by
  decide +kernel
def t200693 : CertTree := (.advance 1 3 t216639)
theorem t200693_ok : checkTreeNode 11 72 13 [4,1,12,11,9,7,3,0,2,6] [] [] t200693 = true := by
  dsimp only [t200693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216639_ok]
  decide +kernel
def t200692 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200692_ok : checkTreeNode 11 72 13 [4,1,0,11,9,7,3,0,2,6] [12] [] t200692 = true := by
  decide +kernel
def t200691 : CertTree := (.conflictDup 3 5 7 10)
theorem t200691_ok : checkTreeNode 11 72 13 [4,1,0,9,11,7,3,12,2,6] [] [] t200691 = true := by
  decide +kernel
def t200690 : CertTree := (.conflictDup 2 4 4 7)
theorem t200690_ok : checkTreeNode 11 72 13 [4,1,12,9,11,7,3,0,2,6] [] [] t200690 = true := by
  decide +kernel
def t200689 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200689_ok : checkTreeNode 11 72 13 [4,1,0,9,11,7,3,0,2,6] [12] [] t200689 = true := by
  decide +kernel
def t200688 : CertTree := (.branch false t216636 [(4,t216637),(7,t216638)])
theorem t200688_ok : checkTreeNode 11 72 13 [4,1,11,9,0,7,3,0,2,6] [] [] t200688 = true := by
  dsimp only [t200688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216636_ok,t216637_ok,t216638_ok]
  decide +kernel
def t200687 : CertTree := (.branch false t216633 [(3,t216634),(7,t216635)])
theorem t200687_ok : checkTreeNode 11 72 13 [4,1,10,0,7,9,3,0,2,6] [] [] t200687 = true := by
  dsimp only [t200687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216633_ok,t216634_ok,t216635_ok]
  decide +kernel
def t200686 : CertTree := (.conflictDup 1 4 7 10)
theorem t200686_ok : checkTreeNode 11 72 13 [4,1,10,9,7,0,3,12,2,6] [] [] t200686 = true := by
  decide +kernel
def t200685 : CertTree := (.conflictDup 0 3 5 7)
theorem t200685_ok : checkTreeNode 11 72 13 [4,1,10,9,7,12,3,0,2,6] [] [] t200685 = true := by
  decide +kernel
def t200684 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200684_ok : checkTreeNode 11 72 13 [4,1,10,9,7,0,3,0,2,6] [12] [] t200684 = true := by
  decide +kernel
def t200683 : CertTree := (.conflictDup 2 4 7 10)
theorem t200683_ok : checkTreeNode 11 72 13 [4,1,9,11,7,0,3,12,2,6] [] [] t200683 = true := by
  decide +kernel
def t200682 : CertTree := (.branch false t216631 [(7,t216632)])
theorem t200682_ok : checkTreeNode 11 72 13 [4,1,9,11,7,12,3,0,2,6] [] [] t200682 = true := by
  dsimp only [t200682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216631_ok,t216632_ok]
  decide +kernel
def t200681 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200681_ok : checkTreeNode 11 72 13 [4,1,9,11,7,0,3,0,2,6] [12] [] t200681 = true := by
  decide +kernel
def t200680 : CertTree := (.branch false t216628 [(4,t216629),(7,t216630)])
theorem t200680_ok : checkTreeNode 11 72 13 [4,1,10,7,0,9,3,0,2,6] [] [] t200680 = true := by
  dsimp only [t200680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216628_ok,t216629_ok,t216630_ok]
  decide +kernel
def t200679 : CertTree := (.advance 6 8 t216627)
theorem t200679_ok : checkTreeNode 11 72 13 [4,1,0,7,9,11,3,10,2,6] [] [] t200679 = true := by
  dsimp only [t200679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216627_ok]
  decide +kernel
def t200678 : CertTree := (.conflictDup 2 4 6 9)
theorem t200678_ok : checkTreeNode 11 72 13 [4,1,10,7,9,0,3,12,2,6] [] [] t200678 = true := by
  decide +kernel
def t200677 : CertTree := (.conflictDup 0 3 5 7)
theorem t200677_ok : checkTreeNode 11 72 13 [4,1,10,7,9,12,3,0,2,6] [] [] t200677 = true := by
  decide +kernel
def t200676 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200676_ok : checkTreeNode 11 72 13 [4,1,10,7,9,0,3,0,2,6] [12] [] t200676 = true := by
  decide +kernel
def t200675 : CertTree := (.conflictDup 0 3 7 9)
theorem t200675_ok : checkTreeNode 11 72 13 [4,1,9,7,11,0,3,12,2,6] [] [] t200675 = true := by
  decide +kernel
def t200674 : CertTree := (.branch false t216625 [(7,t216626)])
theorem t200674_ok : checkTreeNode 11 72 13 [4,1,9,7,11,12,3,0,2,6] [] [] t200674 = true := by
  dsimp only [t200674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216625_ok,t216626_ok]
  decide +kernel
def t200673 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200673_ok : checkTreeNode 11 72 13 [4,1,9,7,11,0,3,0,2,6] [12] [] t200673 = true := by
  decide +kernel
def t200672 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t200672_ok : checkTreeNode 11 72 13 [4,1,0,11,7,6,3,12,2,8] [] [] t200672 = true := by
  decide +kernel
def t200671 : CertTree := (.conflictDup 1 3 4 6)
theorem t200671_ok : checkTreeNode 11 72 13 [4,1,12,11,7,6,3,0,2,8] [] [] t200671 = true := by
  decide +kernel
def t200670 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200670_ok : checkTreeNode 11 72 13 [4,1,0,11,7,6,3,0,2,8] [12] [] t200670 = true := by
  decide +kernel
def t200669 : CertTree := (.conflictDup 4 6 7 9)
theorem t200669_ok : checkTreeNode 11 72 13 [4,1,0,10,6,8,3,12,2,7] [] [] t200669 = true := by
  decide +kernel
def t200668 : CertTree := (.conflictDup 0 3 4 7)
theorem t200668_ok : checkTreeNode 11 72 13 [4,1,12,10,6,8,3,0,2,7] [] [] t200668 = true := by
  decide +kernel
def t200667 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200667_ok : checkTreeNode 11 72 13 [4,1,0,10,6,8,3,0,2,7] [12] [] t200667 = true := by
  decide +kernel
def t200666 : CertTree := (.conflictDup 4 7 7 10)
theorem t200666_ok : checkTreeNode 11 72 13 [4,1,0,6,10,8,3,12,2,7] [] [] t200666 = true := by
  decide +kernel
def t200665 : CertTree := (.conflictDup 2 4 4 6)
theorem t200665_ok : checkTreeNode 11 72 13 [4,1,12,6,10,8,3,0,2,7] [] [] t200665 = true := by
  decide +kernel
def t200664 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200664_ok : checkTreeNode 11 72 13 [4,1,0,6,10,8,3,0,2,7] [12] [] t200664 = true := by
  decide +kernel
def t173942 : CertTree := (.conflictDup 4 7 7 10)
theorem t173942_ok : checkTreeNode 11 72 12 [4,1,0,0,9,7,3,11,2,6] [] [] t173942 = true := by
  decide +kernel
def t173941 : CertTree := (.branch false t200692 [(2,t200693),(7,t200694)])
theorem t173941_ok : checkTreeNode 11 72 12 [4,1,0,11,9,7,3,0,2,6] [] [] t173941 = true := by
  dsimp only [t173941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200692_ok,t200693_ok,t200694_ok]
  decide +kernel
def t173940 : CertTree := (.conflictDup 0 3 4 6)
theorem t173940_ok : checkTreeNode 11 72 12 [4,1,11,0,9,7,3,0,2,6] [] [] t173940 = true := by
  decide +kernel
def t173939 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t173939_ok : checkTreeNode 11 72 12 [4,1,0,0,9,7,3,0,2,6] [11] [] t173939 = true := by
  decide +kernel
def t173938 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t173938_ok : checkTreeNode 11 72 12 [4,1,0,9,0,7,3,11,2,6] [] [] t173938 = true := by
  decide +kernel
def t173937 : CertTree := (.branch false t200689 [(2,t200690),(7,t200691)])
theorem t173937_ok : checkTreeNode 11 72 12 [4,1,0,9,11,7,3,0,2,6] [] [] t173937 = true := by
  dsimp only [t173937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200689_ok,t200690_ok,t200691_ok]
  decide +kernel
def t173936 : CertTree := (.advance 1 3 t200688)
theorem t173936_ok : checkTreeNode 11 72 12 [4,1,11,9,0,7,3,0,2,6] [] [] t173936 = true := by
  dsimp only [t173936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200688_ok]
  decide +kernel
def t173935 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t173935_ok : checkTreeNode 11 72 12 [4,1,0,9,0,7,3,0,2,6] [11] [] t173935 = true := by
  decide +kernel
def t173934 : CertTree := (.conflictDup 4 7 7 10)
theorem t173934_ok : checkTreeNode 11 72 12 [4,1,0,10,7,9,3,11,2,6] [] [] t173934 = true := by
  decide +kernel
def t173933 : CertTree := (.conflictDup 1 3 5 7)
theorem t173933_ok : checkTreeNode 11 72 12 [4,1,11,10,7,9,3,0,2,6] [] [] t173933 = true := by
  decide +kernel
def t173932 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173932_ok : checkTreeNode 11 72 12 [4,1,0,10,7,9,3,0,2,6] [11] [] t173932 = true := by
  decide +kernel
def t173931 : CertTree := (.advance 5 7 t200687)
theorem t173931_ok : checkTreeNode 11 72 12 [4,1,10,0,7,9,3,0,2,6] [] [] t173931 = true := by
  dsimp only [t173931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200687_ok]
  decide +kernel
def t173930 : CertTree := (.conflictDup 4 6 7 10)
theorem t173930_ok : checkTreeNode 11 72 12 [4,1,0,9,7,11,3,10,2,6] [] [] t173930 = true := by
  decide +kernel
def t173929 : CertTree := (.conflictDup 1 3 7 9)
theorem t173929_ok : checkTreeNode 11 72 12 [4,1,11,9,7,0,3,10,2,6] [] [] t173929 = true := by
  decide +kernel
def t173928 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173928_ok : checkTreeNode 11 72 12 [4,1,0,9,7,0,3,10,2,6] [11] [] t173928 = true := by
  decide +kernel
def t173927 : CertTree := (.conflictDup 5 7 7 9)
theorem t173927_ok : checkTreeNode 11 72 12 [4,1,0,9,7,10,3,11,2,6] [] [] t173927 = true := by
  decide +kernel
def t173926 : CertTree := (.conflictDup 2 4 4 7)
theorem t173926_ok : checkTreeNode 11 72 12 [4,1,11,9,7,10,3,0,2,6] [] [] t173926 = true := by
  decide +kernel
def t173925 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173925_ok : checkTreeNode 11 72 12 [4,1,0,9,7,10,3,0,2,6] [11] [] t173925 = true := by
  decide +kernel
def t173924 : CertTree := (.branch false t200684 [(5,t200685),(7,t200686)])
theorem t173924_ok : checkTreeNode 11 72 12 [4,1,10,9,7,0,3,0,2,6] [] [] t173924 = true := by
  dsimp only [t173924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200684_ok,t200685_ok,t200686_ok]
  decide +kernel
def t173923 : CertTree := (.conflictDup 0 3 6 8)
theorem t173923_ok : checkTreeNode 11 72 12 [4,1,9,0,7,0,3,11,2,6] [] [] t173923 = true := by
  decide +kernel
def t173922 : CertTree := (.conflictDup 0 3 5 7)
theorem t173922_ok : checkTreeNode 11 72 12 [4,1,9,0,7,11,3,0,2,6] [] [] t173922 = true := by
  decide +kernel
def t173921 : CertTree := (.branch false t200681 [(5,t200682),(7,t200683)])
theorem t173921_ok : checkTreeNode 11 72 12 [4,1,9,11,7,0,3,0,2,6] [] [] t173921 = true := by
  dsimp only [t173921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200681_ok,t200682_ok,t200683_ok]
  decide +kernel
def t173920 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t173920_ok : checkTreeNode 11 72 12 [4,1,9,0,7,0,3,0,2,6] [11] [] t173920 = true := by
  decide +kernel
def t173919 : CertTree := (.conflictDup 4 6 7 10)
theorem t173919_ok : checkTreeNode 11 72 12 [4,1,0,7,10,9,3,11,2,6] [] [] t173919 = true := by
  decide +kernel
def t173918 : CertTree := (.conflictDup 1 3 5 7)
theorem t173918_ok : checkTreeNode 11 72 12 [4,1,11,7,10,9,3,0,2,6] [] [] t173918 = true := by
  decide +kernel
def t173917 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173917_ok : checkTreeNode 11 72 12 [4,1,0,7,10,9,3,0,2,6] [11] [] t173917 = true := by
  decide +kernel
def t173916 : CertTree := (.advance 5 7 t200680)
theorem t173916_ok : checkTreeNode 11 72 12 [4,1,10,7,0,9,3,0,2,6] [] [] t173916 = true := by
  dsimp only [t173916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200680_ok]
  decide +kernel
def t173915 : CertTree := (.advance 7 9 t200679)
theorem t173915_ok : checkTreeNode 11 72 12 [4,1,0,7,9,11,3,10,2,6] [] [] t173915 = true := by
  dsimp only [t173915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200679_ok]
  decide +kernel
def t173914 : CertTree := (.conflictDup 2 4 7 10)
theorem t173914_ok : checkTreeNode 11 72 12 [4,1,11,7,9,0,3,10,2,6] [] [] t173914 = true := by
  decide +kernel
def t173913 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173913_ok : checkTreeNode 11 72 12 [4,1,0,7,9,0,3,10,2,6] [11] [] t173913 = true := by
  decide +kernel
def t173912 : CertTree := (.conflictDup 4 6 7 10)
theorem t173912_ok : checkTreeNode 11 72 12 [4,1,0,7,9,10,3,11,2,6] [] [] t173912 = true := by
  decide +kernel
def t173911 : CertTree := (.conflictDup 1 4 4 6)
theorem t173911_ok : checkTreeNode 11 72 12 [4,1,11,7,9,10,3,0,2,6] [] [] t173911 = true := by
  decide +kernel
def t173910 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173910_ok : checkTreeNode 11 72 12 [4,1,0,7,9,10,3,0,2,6] [11] [] t173910 = true := by
  decide +kernel
def t173909 : CertTree := (.branch false t200676 [(5,t200677),(7,t200678)])
theorem t173909_ok : checkTreeNode 11 72 12 [4,1,10,7,9,0,3,0,2,6] [] [] t173909 = true := by
  dsimp only [t173909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200676_ok,t200677_ok,t200678_ok]
  decide +kernel
def t173908 : CertTree := (.conflictDup 2 4 6 9)
theorem t173908_ok : checkTreeNode 11 72 12 [4,1,9,7,0,0,3,11,2,6] [] [] t173908 = true := by
  decide +kernel
def t173907 : CertTree := (.conflictDup 0 3 5 7)
theorem t173907_ok : checkTreeNode 11 72 12 [4,1,9,7,0,11,3,0,2,6] [] [] t173907 = true := by
  decide +kernel
def t173906 : CertTree := (.branch false t200673 [(5,t200674),(7,t200675)])
theorem t173906_ok : checkTreeNode 11 72 12 [4,1,9,7,11,0,3,0,2,6] [] [] t173906 = true := by
  dsimp only [t173906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200673_ok,t200674_ok,t200675_ok]
  decide +kernel
def t173905 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t173905_ok : checkTreeNode 11 72 12 [4,1,9,7,0,0,3,0,2,6] [11] [] t173905 = true := by
  decide +kernel
def t173904 : CertTree := (.conflictDup 4 6 7 9)
theorem t173904_ok : checkTreeNode 11 72 12 [4,1,0,0,7,6,3,11,2,8] [] [] t173904 = true := by
  decide +kernel
def t173903 : CertTree := (.branch false t200670 [(2,t200671),(7,t200672)])
theorem t173903_ok : checkTreeNode 11 72 12 [4,1,0,11,7,6,3,0,2,8] [] [] t173903 = true := by
  dsimp only [t173903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200670_ok,t200671_ok,t200672_ok]
  decide +kernel
def t173902 : CertTree := (.conflictDup 0 3 4 7)
theorem t173902_ok : checkTreeNode 11 72 12 [4,1,11,0,7,6,3,0,2,8] [] [] t173902 = true := by
  decide +kernel
def t173901 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t173901_ok : checkTreeNode 11 72 12 [4,1,0,0,7,6,3,0,2,8] [11] [] t173901 = true := by
  decide +kernel
def t173900 : CertTree := (.branch false t200667 [(2,t200668),(7,t200669)])
theorem t173900_ok : checkTreeNode 11 72 12 [4,1,0,10,6,8,3,0,2,7] [] [] t173900 = true := by
  dsimp only [t173900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200667_ok,t200668_ok,t200669_ok]
  decide +kernel
def t173899 : CertTree := (.conflictDup 3 5 5 7)
theorem t173899_ok : checkTreeNode 11 72 12 [4,1,0,8,6,11,3,10,2,7] [] [] t173899 = true := by
  decide +kernel
def t173898 : CertTree := (.conflictDup 2 4 7 10)
theorem t173898_ok : checkTreeNode 11 72 12 [4,1,11,8,6,0,3,10,2,7] [] [] t173898 = true := by
  decide +kernel
def t173897 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173897_ok : checkTreeNode 11 72 12 [4,1,0,8,6,0,3,10,2,7] [11] [] t173897 = true := by
  decide +kernel
def t173896 : CertTree := (.conflictDup 5 7 7 9)
theorem t173896_ok : checkTreeNode 11 72 12 [4,1,0,8,6,10,3,11,2,7] [] [] t173896 = true := by
  decide +kernel
def t173895 : CertTree := (.conflictDup 2 4 4 7)
theorem t173895_ok : checkTreeNode 11 72 12 [4,1,11,8,6,10,3,0,2,7] [] [] t173895 = true := by
  decide +kernel
def t173894 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173894_ok : checkTreeNode 11 72 12 [4,1,0,8,6,10,3,0,2,7] [11] [] t173894 = true := by
  decide +kernel
def t173893 : CertTree := (.branch false t200664 [(2,t200665),(7,t200666)])
theorem t173893_ok : checkTreeNode 11 72 12 [4,1,0,6,10,8,3,0,2,7] [] [] t173893 = true := by
  dsimp only [t173893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200664_ok,t200665_ok,t200666_ok]
  decide +kernel
def t173892 : CertTree := (.conflictDup 4 6 7 10)
theorem t173892_ok : checkTreeNode 11 72 12 [4,1,0,6,8,11,3,10,2,7] [] [] t173892 = true := by
  decide +kernel
def t173891 : CertTree := (.conflictDup 1 3 7 9)
theorem t173891_ok : checkTreeNode 11 72 12 [4,1,11,6,8,0,3,10,2,7] [] [] t173891 = true := by
  decide +kernel
def t173890 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173890_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,3,10,2,7] [11] [] t173890 = true := by
  decide +kernel
def t173889 : CertTree := (.conflictDup 5 7 7 9)
theorem t173889_ok : checkTreeNode 11 72 12 [4,1,0,6,8,10,3,11,2,7] [] [] t173889 = true := by
  decide +kernel
def t173888 : CertTree := (.conflictDup 1 4 4 6)
theorem t173888_ok : checkTreeNode 11 72 12 [4,1,11,6,8,10,3,0,2,7] [] [] t173888 = true := by
  decide +kernel
def t173887 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173887_ok : checkTreeNode 11 72 12 [4,1,0,6,8,10,3,0,2,7] [11] [] t173887 = true := by
  decide +kernel
def t139229 : CertTree := (.conflictDup 4 6 7 9)
theorem t139229_ok : checkTreeNode 11 72 11 [5,1,0,0,4,8,3,10,2,7] [] [] t139229 = true := by
  decide +kernel
def t139228 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t139228_ok : checkTreeNode 11 72 11 [5,1,0,10,4,8,3,0,2,7] [] [] t139228 = true := by
  decide +kernel
def t139227 : CertTree := (.conflictDup 1 3 5 7)
theorem t139227_ok : checkTreeNode 11 72 11 [5,1,10,0,4,8,3,0,2,7] [] [] t139227 = true := by
  decide +kernel
def t139226 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139226_ok : checkTreeNode 11 72 11 [5,1,0,0,4,8,3,0,2,7] [10] [] t139226 = true := by
  decide +kernel
def t139225 : CertTree := (.branch false t173939 [(2,t173940),(3,t173941),(7,t173942)])
theorem t139225_ok : checkTreeNode 11 72 11 [4,1,0,0,9,7,3,0,2,6] [] [] t139225 = true := by
  dsimp only [t139225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173939_ok,t173940_ok,t173941_ok,t173942_ok]
  decide +kernel
def t139224 : CertTree := (.branch false t173935 [(2,t173936),(4,t173937),(7,t173938)])
theorem t139224_ok : checkTreeNode 11 72 11 [4,1,0,9,0,7,3,0,2,6] [] [] t139224 = true := by
  dsimp only [t139224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173935_ok,t173936_ok,t173937_ok,t173938_ok]
  decide +kernel
def t139223 : CertTree := (.conflictDup 5 7 7 9)
theorem t139223_ok : checkTreeNode 11 72 11 [4,1,0,0,7,9,3,10,2,6] [] [] t139223 = true := by
  decide +kernel
def t139222 : CertTree := (.branch false t173932 [(2,t173933),(7,t173934)])
theorem t139222_ok : checkTreeNode 11 72 11 [4,1,0,10,7,9,3,0,2,6] [] [] t139222 = true := by
  dsimp only [t139222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173932_ok,t173933_ok,t173934_ok]
  decide +kernel
def t139221 : CertTree := (.advance 1 3 t173931)
theorem t139221_ok : checkTreeNode 11 72 11 [4,1,10,0,7,9,3,0,2,6] [] [] t139221 = true := by
  dsimp only [t139221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173931_ok]
  decide +kernel
def t139220 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139220_ok : checkTreeNode 11 72 11 [4,1,0,0,7,9,3,0,2,6] [10] [] t139220 = true := by
  decide +kernel
def t139219 : CertTree := (.branch false t173928 [(2,t173929),(5,t173930)])
theorem t139219_ok : checkTreeNode 11 72 11 [4,1,0,9,7,0,3,10,2,6] [] [] t139219 = true := by
  dsimp only [t139219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173928_ok,t173929_ok,t173930_ok]
  decide +kernel
def t139218 : CertTree := (.branch false t173925 [(2,t173926),(7,t173927)])
theorem t139218_ok : checkTreeNode 11 72 11 [4,1,0,9,7,10,3,0,2,6] [] [] t139218 = true := by
  dsimp only [t139218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173925_ok,t173926_ok,t173927_ok]
  decide +kernel
def t139217 : CertTree := (.advance 1 3 t173924)
theorem t139217_ok : checkTreeNode 11 72 11 [4,1,10,9,7,0,3,0,2,6] [] [] t139217 = true := by
  dsimp only [t139217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173924_ok]
  decide +kernel
def t139216 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139216_ok : checkTreeNode 11 72 11 [4,1,0,9,7,0,3,0,2,6] [10] [] t139216 = true := by
  decide +kernel
def t139215 : CertTree := (.branch false t173920 [(3,t173921),(5,t173922),(7,t173923)])
theorem t139215_ok : checkTreeNode 11 72 11 [4,1,9,0,7,0,3,0,2,6] [] [] t139215 = true := by
  dsimp only [t139215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173920_ok,t173921_ok,t173922_ok,t173923_ok]
  decide +kernel
def t139214 : CertTree := (.conflictDup 5 7 7 9)
theorem t139214_ok : checkTreeNode 11 72 11 [4,1,0,7,0,9,3,10,2,6] [] [] t139214 = true := by
  decide +kernel
def t139213 : CertTree := (.branch false t173917 [(2,t173918),(7,t173919)])
theorem t139213_ok : checkTreeNode 11 72 11 [4,1,0,7,10,9,3,0,2,6] [] [] t139213 = true := by
  dsimp only [t139213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173917_ok,t173918_ok,t173919_ok]
  decide +kernel
def t139212 : CertTree := (.advance 1 3 t173916)
theorem t139212_ok : checkTreeNode 11 72 11 [4,1,10,7,0,9,3,0,2,6] [] [] t139212 = true := by
  dsimp only [t139212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173916_ok]
  decide +kernel
def t139211 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139211_ok : checkTreeNode 11 72 11 [4,1,0,7,0,9,3,0,2,6] [10] [] t139211 = true := by
  decide +kernel
def t139210 : CertTree := (.branch false t173913 [(2,t173914),(5,t173915)])
theorem t139210_ok : checkTreeNode 11 72 11 [4,1,0,7,9,0,3,10,2,6] [] [] t139210 = true := by
  dsimp only [t139210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173913_ok,t173914_ok,t173915_ok]
  decide +kernel
def t139209 : CertTree := (.branch false t173910 [(2,t173911),(7,t173912)])
theorem t139209_ok : checkTreeNode 11 72 11 [4,1,0,7,9,10,3,0,2,6] [] [] t139209 = true := by
  dsimp only [t139209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173910_ok,t173911_ok,t173912_ok]
  decide +kernel
def t139208 : CertTree := (.advance 1 3 t173909)
theorem t139208_ok : checkTreeNode 11 72 11 [4,1,10,7,9,0,3,0,2,6] [] [] t139208 = true := by
  dsimp only [t139208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173909_ok]
  decide +kernel
def t139207 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139207_ok : checkTreeNode 11 72 11 [4,1,0,7,9,0,3,0,2,6] [10] [] t139207 = true := by
  decide +kernel
def t139206 : CertTree := (.branch false t173905 [(4,t173906),(5,t173907),(7,t173908)])
theorem t139206_ok : checkTreeNode 11 72 11 [4,1,9,7,0,0,3,0,2,6] [] [] t139206 = true := by
  dsimp only [t139206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173905_ok,t173906_ok,t173907_ok,t173908_ok]
  decide +kernel
def t139205 : CertTree := (.branch false t173901 [(2,t173902),(3,t173903),(7,t173904)])
theorem t139205_ok : checkTreeNode 11 72 11 [4,1,0,0,7,6,3,0,2,8] [] [] t139205 = true := by
  dsimp only [t139205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173901_ok,t173902_ok,t173903_ok,t173904_ok]
  decide +kernel
def t139204 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t139204_ok : checkTreeNode 11 72 11 [4,1,0,0,6,8,3,10,2,7] [] [] t139204 = true := by
  decide +kernel
def t139203 : CertTree := (.advance 5 7 t173900)
theorem t139203_ok : checkTreeNode 11 72 11 [4,1,0,10,6,8,3,0,2,7] [] [] t139203 = true := by
  dsimp only [t139203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173900_ok]
  decide +kernel
def t139202 : CertTree := (.conflictDup 1 3 5 7)
theorem t139202_ok : checkTreeNode 11 72 11 [4,1,10,0,6,8,3,0,2,7] [] [] t139202 = true := by
  decide +kernel
def t139201 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139201_ok : checkTreeNode 11 72 11 [4,1,0,0,6,8,3,0,2,7] [10] [] t139201 = true := by
  decide +kernel
def t139200 : CertTree := (.branch false t173897 [(2,t173898),(5,t173899)])
theorem t139200_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,3,10,2,7] [] [] t139200 = true := by
  dsimp only [t139200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173897_ok,t173898_ok,t173899_ok]
  decide +kernel
def t139199 : CertTree := (.branch false t173894 [(2,t173895),(7,t173896)])
theorem t139199_ok : checkTreeNode 11 72 11 [4,1,0,8,6,10,3,0,2,7] [] [] t139199 = true := by
  dsimp only [t139199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173894_ok,t173895_ok,t173896_ok]
  decide +kernel
def t139198 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t139198_ok : checkTreeNode 11 72 11 [4,1,10,8,6,0,3,0,2,7] [] [] t139198 = true := by
  decide +kernel
def t139197 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139197_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,3,0,2,7] [10] [] t139197 = true := by
  decide +kernel
def t139196 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t139196_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,3,10,2,7] [] [] t139196 = true := by
  decide +kernel
def t139195 : CertTree := (.advance 5 7 t173893)
theorem t139195_ok : checkTreeNode 11 72 11 [4,1,0,6,10,8,3,0,2,7] [] [] t139195 = true := by
  dsimp only [t139195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173893_ok]
  decide +kernel
def t139194 : CertTree := (.conflictDup 1 3 5 7)
theorem t139194_ok : checkTreeNode 11 72 11 [4,1,10,6,0,8,3,0,2,7] [] [] t139194 = true := by
  decide +kernel
def t139193 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139193_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,3,0,2,7] [10] [] t139193 = true := by
  decide +kernel
def t139192 : CertTree := (.branch false t173890 [(2,t173891),(5,t173892)])
theorem t139192_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,3,10,2,7] [] [] t139192 = true := by
  dsimp only [t139192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173890_ok,t173891_ok,t173892_ok]
  decide +kernel
def t139191 : CertTree := (.branch false t173887 [(2,t173888),(7,t173889)])
theorem t139191_ok : checkTreeNode 11 72 11 [4,1,0,6,8,10,3,0,2,7] [] [] t139191 = true := by
  dsimp only [t139191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173887_ok,t173888_ok,t173889_ok]
  decide +kernel
def t139190 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t139190_ok : checkTreeNode 11 72 11 [4,1,10,6,8,0,3,0,2,7] [] [] t139190 = true := by
  decide +kernel
def t139189 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139189_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,3,0,2,7] [10] [] t139189 = true := by
  decide +kernel
def t100221 : CertTree := (.branch false t139226 [(2,t139227),(3,t139228),(7,t139229)])
theorem t100221_ok : checkTreeNode 11 72 10 [5,1,0,0,4,8,3,0,2,7] [] [] t100221 = true := by
  dsimp only [t100221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139226_ok,t139227_ok,t139228_ok,t139229_ok]
  decide +kernel
def t100220 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t100220_ok : checkTreeNode 11 72 10 [4,1,0,0,0,7,3,9,2,6] [] [] t100220 = true := by
  decide +kernel
def t100219 : CertTree := (.advance 5 7 t139225)
theorem t100219_ok : checkTreeNode 11 72 10 [4,1,0,0,9,7,3,0,2,6] [] [] t100219 = true := by
  dsimp only [t100219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139225_ok]
  decide +kernel
def t100218 : CertTree := (.advance 5 7 t139224)
theorem t100218_ok : checkTreeNode 11 72 10 [4,1,0,9,0,7,3,0,2,6] [] [] t100218 = true := by
  dsimp only [t100218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139224_ok]
  decide +kernel
def t100217 : CertTree := (.conflictDup 1 3 5 7)
theorem t100217_ok : checkTreeNode 11 72 10 [4,1,9,0,0,7,3,0,2,6] [] [] t100217 = true := by
  decide +kernel
def t100216 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t100216_ok : checkTreeNode 11 72 10 [4,1,0,0,0,7,3,0,2,6] [9] [] t100216 = true := by
  decide +kernel
def t100215 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t100215_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,3,9,2,6] [] [] t100215 = true := by
  decide +kernel
def t100214 : CertTree := (.branch false t139220 [(2,t139221),(3,t139222),(7,t139223)])
theorem t100214_ok : checkTreeNode 11 72 10 [4,1,0,0,7,9,3,0,2,6] [] [] t100214 = true := by
  dsimp only [t100214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139220_ok,t139221_ok,t139222_ok,t139223_ok]
  decide +kernel
def t100213 : CertTree := (.branch false t139216 [(2,t139217),(5,t139218),(7,t139219)])
theorem t100213_ok : checkTreeNode 11 72 10 [4,1,0,9,7,0,3,0,2,6] [] [] t100213 = true := by
  dsimp only [t100213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139216_ok,t139217_ok,t139218_ok,t139219_ok]
  decide +kernel
def t100212 : CertTree := (.advance 1 3 t139215)
theorem t100212_ok : checkTreeNode 11 72 10 [4,1,9,0,7,0,3,0,2,6] [] [] t100212 = true := by
  dsimp only [t100212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139215_ok]
  decide +kernel
def t100211 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100211_ok : checkTreeNode 11 72 10 [4,1,0,0,7,0,3,0,2,6] [9] [] t100211 = true := by
  decide +kernel
def t100210 : CertTree := (.dual 5 [(1,p 0x89a294824418818c2),(1,p 0x1a294a)] [])
theorem t100210_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,3,9,2,6] [] [] t100210 = true := by
  decide +kernel
def t100209 : CertTree := (.branch false t139211 [(2,t139212),(4,t139213),(7,t139214)])
theorem t100209_ok : checkTreeNode 11 72 10 [4,1,0,7,0,9,3,0,2,6] [] [] t100209 = true := by
  dsimp only [t100209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139211_ok,t139212_ok,t139213_ok,t139214_ok]
  decide +kernel
def t100208 : CertTree := (.branch false t139207 [(2,t139208),(5,t139209),(7,t139210)])
theorem t100208_ok : checkTreeNode 11 72 10 [4,1,0,7,9,0,3,0,2,6] [] [] t100208 = true := by
  dsimp only [t100208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139207_ok,t139208_ok,t139209_ok,t139210_ok]
  decide +kernel
def t100207 : CertTree := (.advance 1 3 t139206)
theorem t100207_ok : checkTreeNode 11 72 10 [4,1,9,7,0,0,3,0,2,6] [] [] t100207 = true := by
  dsimp only [t100207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139206_ok]
  decide +kernel
def t100206 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100206_ok : checkTreeNode 11 72 10 [4,1,0,7,0,0,3,0,2,6] [9] [] t100206 = true := by
  decide +kernel
def t100205 : CertTree := (.advance 8 10 t139205)
theorem t100205_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,3,0,2,8] [] [] t100205 = true := by
  dsimp only [t100205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139205_ok]
  decide +kernel
def t100204 : CertTree := (.branch false t139201 [(2,t139202),(3,t139203),(7,t139204)])
theorem t100204_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,3,0,2,7] [] [] t100204 = true := by
  dsimp only [t100204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139201_ok,t139202_ok,t139203_ok,t139204_ok]
  decide +kernel
def t100203 : CertTree := (.branch false t139197 [(2,t139198),(5,t139199),(7,t139200)])
theorem t100203_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,3,0,2,7] [] [] t100203 = true := by
  dsimp only [t100203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139197_ok,t139198_ok,t139199_ok,t139200_ok]
  decide +kernel
def t100202 : CertTree := (.branch false t139193 [(2,t139194),(4,t139195),(7,t139196)])
theorem t100202_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,3,0,2,7] [] [] t100202 = true := by
  dsimp only [t100202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139193_ok,t139194_ok,t139195_ok,t139196_ok]
  decide +kernel
def t100201 : CertTree := (.branch false t139189 [(2,t139190),(5,t139191),(7,t139192)])
theorem t100201_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,3,0,2,7] [] [] t100201 = true := by
  dsimp only [t100201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139189_ok,t139190_ok,t139191_ok,t139192_ok]
  decide +kernel
def t61865 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t61865_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,3,8,2,7] [] [] t61865 = true := by
  decide +kernel
def t61864 : CertTree := (.advance 8 10 t100221)
theorem t61864_ok : checkTreeNode 11 72 9 [5,1,0,0,4,8,3,0,2,7] [] [] t61864 = true := by
  dsimp only [t61864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100221_ok]
  decide +kernel
def t61863 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t61863_ok : checkTreeNode 11 72 9 [5,1,0,8,4,0,3,0,2,7] [] [] t61863 = true := by
  decide +kernel
def t61862 : CertTree := (.conflictDup 1 3 8 10)
theorem t61862_ok : checkTreeNode 11 72 9 [5,1,8,0,4,0,3,0,2,7] [] [] t61862 = true := by
  decide +kernel
def t61861 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t61861_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,3,0,2,7] [8] [] t61861 = true := by
  decide +kernel
def t61860 : CertTree := (.branch false t100216 [(2,t100217),(3,t100218),(4,t100219),(7,t100220)])
theorem t61860_ok : checkTreeNode 11 72 9 [4,1,0,0,0,7,3,0,2,6] [] [] t61860 = true := by
  dsimp only [t61860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100216_ok,t100217_ok,t100218_ok,t100219_ok,t100220_ok]
  decide +kernel
def t61859 : CertTree := (.branch false t100211 [(2,t100212),(3,t100213),(5,t100214),(7,t100215)])
theorem t61859_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,3,0,2,6] [] [] t61859 = true := by
  dsimp only [t61859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100211_ok,t100212_ok,t100213_ok,t100214_ok,t100215_ok]
  decide +kernel
def t61858 : CertTree := (.branch false t100206 [(2,t100207),(4,t100208),(5,t100209),(7,t100210)])
theorem t61858_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,3,0,2,6] [] [] t61858 = true := by
  dsimp only [t61858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100206_ok,t100207_ok,t100208_ok,t100209_ok,t100210_ok]
  decide +kernel
def t61857 : CertTree := (.advance 5 7 t100205)
theorem t61857_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,3,0,2,8] [] [] t61857 = true := by
  dsimp only [t61857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100205_ok]
  decide +kernel
def t61856 : CertTree := (.conflictDup 4 6 6 9)
theorem t61856_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,3,8,2,0] [] [] t61856 = true := by
  decide +kernel
def t61855 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t61855_ok : checkTreeNode 11 72 9 [4,1,0,8,7,6,3,0,2,0] [] [] t61855 = true := by
  decide +kernel
def t61854 : CertTree := (.conflictDup 1 3 5 7)
theorem t61854_ok : checkTreeNode 11 72 9 [4,1,8,0,7,6,3,0,2,0] [] [] t61854 = true := by
  decide +kernel
def t61853 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61853_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,3,0,2,0] [8] [] t61853 = true := by
  decide +kernel
def t61852 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t61852_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,3,8,2,7] [] [] t61852 = true := by
  decide +kernel
def t61851 : CertTree := (.advance 8 10 t100204)
theorem t61851_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,3,0,2,7] [] [] t61851 = true := by
  dsimp only [t61851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100204_ok]
  decide +kernel
def t61850 : CertTree := (.advance 8 10 t100203)
theorem t61850_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,3,0,2,7] [] [] t61850 = true := by
  dsimp only [t61850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100203_ok]
  decide +kernel
def t61849 : CertTree := (.conflictDup 1 3 8 10)
theorem t61849_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,3,0,2,7] [] [] t61849 = true := by
  decide +kernel
def t61848 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t61848_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,3,0,2,7] [8] [] t61848 = true := by
  decide +kernel
def t61847 : CertTree := (.conflictDup 5 7 8 10)
theorem t61847_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,3,0,2,8] [] [] t61847 = true := by
  decide +kernel
def t61846 : CertTree := (.conflictDup 5 7 7 9)
theorem t61846_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,3,8,2,0] [] [] t61846 = true := by
  decide +kernel
def t61845 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t61845_ok : checkTreeNode 11 72 9 [4,1,0,8,6,7,3,0,2,0] [] [] t61845 = true := by
  decide +kernel
def t61844 : CertTree := (.conflictDup 0 3 4 6)
theorem t61844_ok : checkTreeNode 11 72 9 [4,1,8,0,6,7,3,0,2,0] [] [] t61844 = true := by
  decide +kernel
def t61843 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61843_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,3,0,2,0] [8] [] t61843 = true := by
  decide +kernel
def t61842 : CertTree := (.dual 5 [(1,p 0x79a294824418818c2),(2,p 0x1a294a)] [])
theorem t61842_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,3,8,2,7] [] [] t61842 = true := by
  decide +kernel
def t61841 : CertTree := (.advance 8 10 t100202)
theorem t61841_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,3,0,2,7] [] [] t61841 = true := by
  dsimp only [t61841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100202_ok]
  decide +kernel
def t61840 : CertTree := (.advance 8 10 t100201)
theorem t61840_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,3,0,2,7] [] [] t61840 = true := by
  dsimp only [t61840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100201_ok]
  decide +kernel
def t61839 : CertTree := (.conflictDup 1 3 8 10)
theorem t61839_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,3,0,2,7] [] [] t61839 = true := by
  decide +kernel
def t61838 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t61838_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,3,0,2,7] [8] [] t61838 = true := by
  decide +kernel
def t31656 : CertTree := (.branch false t61861 [(2,t61862),(3,t61863),(5,t61864),(7,t61865)])
theorem t31656_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,3,0,2,7] [] [] t31656 = true := by
  dsimp only [t31656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61861_ok,t61862_ok,t61863_ok,t61864_ok,t61865_ok]
  decide +kernel
def t31655 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31655_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,3,7,2,0] [] [] t31655 = true := by
  decide +kernel
def t31654 : CertTree := (.dual 10004 [(189,p 0x1529492a520e290614828f3c718830c2),(377,p 0x1529492a520e290614828f34618828c2),(189,p 0x1529492a520e290612828f34618828c2),(377,p 0x54a52499083891c318818c2),(2453,p 0x2a5292)] [])
theorem t31654_ok : checkTreeNode 11 72 8 [5,1,0,0,4,7,3,0,2,0] [] [] t31654 = true := by
  decide +kernel
def t31653 : CertTree := (.dual 8 [(1,p 0x1529492a520e4c731439882c518820c2)] [])
theorem t31653_ok : checkTreeNode 11 72 8 [5,1,0,7,4,0,3,0,2,0] [] [] t31653 = true := by
  decide +kernel
def t31652 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t31652_ok : checkTreeNode 11 72 8 [5,1,7,0,4,0,3,0,2,0] [] [] t31652 = true := by
  decide +kernel
def t31651 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31651_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,3,0,2,0] [7] [] t31651 = true := by
  decide +kernel
def t31650 : CertTree := (.dual 5 [(1,p 0x113cb24418818c2),(1,p 0x162108)] [])
theorem t31650_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,3,7,2,6] [] [] t31650 = true := by
  decide +kernel
def t31649 : CertTree := (.advance 8 10 t61860)
theorem t31649_ok : checkTreeNode 11 72 8 [4,1,0,0,0,7,3,0,2,6] [] [] t31649 = true := by
  dsimp only [t31649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61860_ok]
  decide +kernel
def t31648 : CertTree := (.advance 8 10 t61859)
theorem t31648_ok : checkTreeNode 11 72 8 [4,1,0,0,7,0,3,0,2,6] [] [] t31648 = true := by
  dsimp only [t31648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61859_ok]
  decide +kernel
def t31647 : CertTree := (.advance 8 10 t61858)
theorem t31647_ok : checkTreeNode 11 72 8 [4,1,0,7,0,0,3,0,2,6] [] [] t31647 = true := by
  dsimp only [t31647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61858_ok]
  decide +kernel
def t31646 : CertTree := (.conflictDup 1 3 8 10)
theorem t31646_ok : checkTreeNode 11 72 8 [4,1,7,0,0,0,3,0,2,6] [] [] t31646 = true := by
  decide +kernel
def t31645 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t31645_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,3,0,2,6] [7] [] t31645 = true := by
  decide +kernel
def t31644 : CertTree := (.conflictDup 5 7 8 10)
theorem t31644_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,3,0,2,7] [] [] t31644 = true := by
  decide +kernel
def t31643 : CertTree := (.conflictDup 5 7 7 9)
theorem t31643_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,3,7,2,0] [] [] t31643 = true := by
  decide +kernel
def t31642 : CertTree := (.branch false t61853 [(2,t61854),(3,t61855),(7,t61856),(9,t61857)])
theorem t31642_ok : checkTreeNode 11 72 8 [4,1,0,0,7,6,3,0,2,0] [] [] t31642 = true := by
  dsimp only [t31642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61853_ok,t61854_ok,t61855_ok,t61856_ok,t61857_ok]
  decide +kernel
def t31641 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t31641_ok : checkTreeNode 11 72 8 [4,1,0,7,0,6,3,0,2,0] [] [] t31641 = true := by
  decide +kernel
def t31640 : CertTree := (.dual 9999 [(185,p 0x1529492a520e29062678c41862082902),(926,p 0x1529492a4a0e25061e58841842082102),(741,p 0x2a529225081a2108),(2407,p 0x152949162108)] [])
theorem t31640_ok : checkTreeNode 11 72 8 [4,1,7,0,0,6,3,0,2,0] [] [] t31640 = true := by
  decide +kernel
def t31639 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31639_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,3,0,2,0] [7] [] t31639 = true := by
  decide +kernel
def t31638 : CertTree := (.branch false t61848 [(2,t61849),(3,t61850),(5,t61851),(7,t61852)])
theorem t31638_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,3,0,2,7] [] [] t31638 = true := by
  dsimp only [t31638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61848_ok,t61849_ok,t61850_ok,t61851_ok,t61852_ok]
  decide +kernel
def t31637 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t31637_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,3,7,2,0] [] [] t31637 = true := by
  decide +kernel
def t31636 : CertTree := (.branch false t61843 [(2,t61844),(3,t61845),(7,t61846),(9,t61847)])
theorem t31636_ok : checkTreeNode 11 72 8 [4,1,0,0,6,7,3,0,2,0] [] [] t31636 = true := by
  dsimp only [t31636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61843_ok,t61844_ok,t61845_ok,t61846_ok,t61847_ok]
  decide +kernel
def t31635 : CertTree := (.dual 8 [(1,p 0x1529492a520e4c731439882c518820c2)] [])
theorem t31635_ok : checkTreeNode 11 72 8 [4,1,0,7,6,0,3,0,2,0] [] [] t31635 = true := by
  decide +kernel
def t31634 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t31634_ok : checkTreeNode 11 72 8 [4,1,7,0,6,0,3,0,2,0] [] [] t31634 = true := by
  decide +kernel
def t31633 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31633_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,3,0,2,0] [7] [] t31633 = true := by
  decide +kernel
def t31632 : CertTree := (.branch false t61838 [(2,t61839),(4,t61840),(5,t61841),(7,t61842)])
theorem t31632_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,3,0,2,7] [] [] t31632 = true := by
  dsimp only [t31632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61838_ok,t61839_ok,t61840_ok,t61841_ok,t61842_ok]
  decide +kernel
def t31631 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t31631_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,3,7,2,0] [] [] t31631 = true := by
  decide +kernel
def t31630 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t31630_ok : checkTreeNode 11 72 8 [4,1,0,6,0,7,3,0,2,0] [] [] t31630 = true := by
  decide +kernel
def t31629 : CertTree := (.dual 8 [(1,p 0x1529492a520e4c731439882c518820c2)] [])
theorem t31629_ok : checkTreeNode 11 72 8 [4,1,0,6,7,0,3,0,2,0] [] [] t31629 = true := by
  decide +kernel
def t31628 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31628_ok : checkTreeNode 11 72 8 [4,1,7,6,0,0,3,0,2,0] [] [] t31628 = true := by
  decide +kernel
def t31627 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31627_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,3,0,2,0] [7] [] t31627 = true := by
  decide +kernel
def t13285 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13285_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,3,6,2,5] [] [] t13285 = true := by
  decide +kernel
def t13284 : CertTree := (.dual 100 [(6,p 0x54a41c520c29051e78e310b),(4,p 0x2a520e2106164883107),(1,p 0x3863105),(56,p 0x3)] [])
theorem t13284_ok : checkTreeNode 11 72 7 [0,1,0,0,4,6,3,0,2,5] [] [] t13284 = true := by
  decide +kernel
def t13283 : CertTree := (.dual 16 [(1,p 0x54a41c990628731058a3109),(1,p 0x54a41c88e628731058a3109),(4,p 0x5)] [])
theorem t13283_ok : checkTreeNode 11 72 7 [0,1,0,6,4,0,3,0,2,5] [] [] t13283 = true := by
  decide +kernel
def t13282 : CertTree := (.conflictDup 1 3 8 10)
theorem t13282_ok : checkTreeNode 11 72 7 [0,1,6,0,4,0,3,0,2,5] [] [] t13282 = true := by
  decide +kernel
def t13281 : CertTree := (.conflictDup 0 2 8 10)
theorem t13281_ok : checkTreeNode 11 72 7 [6,1,0,0,4,0,3,0,2,5] [] [] t13281 = true := by
  decide +kernel
def t13280 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13280_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,3,0,2,5] [6] [] t13280 = true := by
  decide +kernel
def t13279 : CertTree := (.branch false t31651 [(2,t31652),(3,t31653),(5,t31654),(7,t31655),(9,t31656)])
theorem t13279_ok : checkTreeNode 11 72 7 [5,1,0,0,4,0,3,0,2,0] [] [] t13279 = true := by
  dsimp only [t13279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31651_ok,t31652_ok,t31653_ok,t31654_ok,t31655_ok,t31656_ok]
  decide +kernel
def t13278 : CertTree := (.branch false t31645 [(2,t31646),(3,t31647),(4,t31648),(5,t31649),(7,t31650)])
theorem t13278_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,3,0,2,6] [] [] t13278 = true := by
  dsimp only [t13278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31645_ok,t31646_ok,t31647_ok,t31648_ok,t31649_ok,t31650_ok]
  decide +kernel
def t13277 : CertTree := (.dual 10000 [(833,p 0x2a5292294814a3933cd24418820c2),(834,p 0x15294914a40f34b1c318818c2),(833,p 0x15294914a40f2cb1c318818c2),(1667,p 0x294a162108)] [])
theorem t13277_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,3,6,2,0] [] [] t13277 = true := by
  decide +kernel
def t13276 : CertTree := (.branch false t31639 [(2,t31640),(3,t31641),(4,t31642),(7,t31643),(9,t31644)])
theorem t13276_ok : checkTreeNode 11 72 7 [4,1,0,0,0,6,3,0,2,0] [] [] t13276 = true := by
  dsimp only [t13276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31639_ok,t31640_ok,t31641_ok,t31642_ok,t31643_ok,t31644_ok]
  decide +kernel
def t13275 : CertTree := (.branch false t31633 [(2,t31634),(3,t31635),(5,t31636),(7,t31637),(9,t31638)])
theorem t13275_ok : checkTreeNode 11 72 7 [4,1,0,0,6,0,3,0,2,0] [] [] t13275 = true := by
  dsimp only [t13275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31633_ok,t31634_ok,t31635_ok,t31636_ok,t31637_ok,t31638_ok]
  decide +kernel
def t13274 : CertTree := (.branch false t31627 [(2,t31628),(4,t31629),(5,t31630),(7,t31631),(9,t31632)])
theorem t13274_ok : checkTreeNode 11 72 7 [4,1,0,6,0,0,3,0,2,0] [] [] t13274 = true := by
  dsimp only [t13274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31627_ok,t31628_ok,t31629_ok,t31630_ok,t31631_ok,t31632_ok]
  decide +kernel
def t13273 : CertTree := (.dual 4 [(1,p 0x152949264a0e3cf2c420c2104),(2,p 0x5294)] [])
theorem t13273_ok : checkTreeNode 11 72 7 [4,1,6,0,0,0,3,0,2,0] [] [] t13273 = true := by
  decide +kernel
def t13272 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t13272_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,3,0,2,0] [6] [] t13272 = true := by
  decide +kernel
def t4304 : CertTree := (.branch false t13280 [(0,t13281),(2,t13282),(3,t13283),(5,t13284),(7,t13285)])
theorem t4304_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,3,0,2,5] [] [] t4304 = true := by
  dsimp only [t4304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13280_ok,t13281_ok,t13282_ok,t13283_ok,t13284_ok,t13285_ok]
  decide +kernel
def t4303 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t4303_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,3,5,2,0] [] [] t4303 = true := by
  decide +kernel
def t4302 : CertTree := (.dual 9999 [(571,p 0x2a529254a41c520c29051e68c310d),(858,p 0x2a529229081a3863107),(285,p 0xa94a4884203863105),(286,p 0x294a108405),(2857,p 0x14a503)] [])
theorem t4302_ok : checkTreeNode 11 72 6 [0,1,0,0,4,5,3,0,2,0] [] [] t4302 = true := by
  decide +kernel
def t4301 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t4301_ok : checkTreeNode 11 72 6 [0,1,0,5,4,0,3,0,2,0] [] [] t4301 = true := by
  decide +kernel
def t4300 : CertTree := (.dual 10000 [(769,p 0x2a529254a41c992628f18830a410b),(385,p 0x1529492a520e3c731458a4187),(5000,p 0x14a503)] [])
theorem t4300_ok : checkTreeNode 11 72 6 [0,1,5,0,4,0,3,0,2,0] [] [] t4300 = true := by
  decide +kernel
def t4299 : CertTree := (.advance 0 2 t13279)
theorem t4299_ok : checkTreeNode 11 72 6 [5,1,0,0,4,0,3,0,2,0] [] [] t4299 = true := by
  dsimp only [t4299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13279_ok]
  decide +kernel
def t4298 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t4298_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,3,0,2,0] [5] [] t4298 = true := by
  decide +kernel
def t4297 : CertTree := (.branch false t13272 [(2,t13273),(3,t13274),(4,t13275),(5,t13276),(7,t13277),(9,t13278)])
theorem t4297_ok : checkTreeNode 11 72 6 [4,1,0,0,0,0,3,0,2,0] [] [] t4297 = true := by
  dsimp only [t4297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13272_ok,t13273_ok,t13274_ok,t13275_ok,t13276_ok,t13277_ok,t13278_ok]
  decide +kernel
def t1076 : CertTree := (.dual 30 [(1,p 0x54a524529029472a89e68a310b),(2,p 0x54a524529029472279a5883109),(2,p 0x2a529229481e6963863107),(1,p 0x1529491a5884205),(9,p 0x14a503)] [])
theorem t1076_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,3,4,2,0] [] [] t1076 = true := by
  decide +kernel
def t1075 : CertTree := (.dual 10001 [(294,p 0x54a524a94838a41889e68c3109),(662,p 0x54a524a94838a41879e4883109),(1103,p 0xa94a4884206923863105),(441,p 0x54a5245923863105),(147,p 0x54a5245884205),(441,p 0x152949084205),(956,p 0x14a505)] [])
theorem t1075_ok : checkTreeNode 11 72 5 [0,1,0,0,0,4,3,0,2,0] [] [] t1075 = true := by
  decide +kernel
def t1074 : CertTree := (.branch false t4298 [(0,t4299),(2,t4300),(3,t4301),(5,t4302),(7,t4303),(9,t4304)])
theorem t1074_ok : checkTreeNode 11 72 5 [0,1,0,0,4,0,3,0,2,0] [] [] t1074 = true := by
  dsimp only [t1074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4298_ok,t4299_ok,t4300_ok,t4301_ok,t4302_ok,t4303_ok,t4304_ok]
  decide +kernel
def t1073 : CertTree := (.dual 8 [(1,p 0x54a524a9483933c729058a3109),(2,p 0xa94a485)] [])
theorem t1073_ok : checkTreeNode 11 72 5 [0,1,0,4,0,0,3,0,2,0] [] [] t1073 = true := by
  decide +kernel
def t1072 : CertTree := (.dual 10000 [(294,p 0x54a524a94838f3cb14830a4109),(1471,p 0x54a524a90838f3cb1083084107),(588,p 0x15294914840f3491083084107),(294,p 0x2a529225081a5884207),(882,p 0x54a52468a5285)] [])
theorem t1072_ok : checkTreeNode 11 72 5 [0,1,4,0,0,0,3,0,2,0] [] [] t1072 = true := by
  decide +kernel
def t1071 : CertTree := (.advance 0 2 t4297)
theorem t1071_ok : checkTreeNode 11 72 5 [4,1,0,0,0,0,3,0,2,0] [] [] t1071 = true := by
  dsimp only [t1071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4297_ok]
  decide +kernel
end Pure11L72
