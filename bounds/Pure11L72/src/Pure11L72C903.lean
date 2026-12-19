import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228182 : CertTree := (.conflictDup 0 4 5 8)
theorem t228182_ok : checkTreeNode 11 72 16 [4,6,15,1,13,8,11,7,2,3] [] [] t228182 = true := by
  decide +kernel
def t228181 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228181_ok : checkTreeNode 11 72 16 [4,6,0,1,13,8,11,7,2,3] [15] [] t228181 = true := by
  decide +kernel
def t225196 : CertTree := (.branch false t228181 [(2,t228182)])
theorem t225196_ok : checkTreeNode 11 72 15 [4,6,0,1,13,8,11,7,2,3] [] [] t225196 = true := by
  dsimp only [t225196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228181_ok,t228182_ok]
  decide +kernel
def t225140 : CertTree := (.conflictDup 1 4 7 10)
theorem t225140_ok : checkTreeNode 11 72 15 [3,2,14,1,8,12,11,7,6,4] [] [] t225140 = true := by
  decide +kernel
def t225139 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225139_ok : checkTreeNode 11 72 15 [3,2,0,1,8,12,11,7,6,4] [14] [] t225139 = true := by
  decide +kernel
def t218843 : CertTree := (.advance 3 5 t225196)
theorem t218843_ok : checkTreeNode 11 72 14 [4,6,0,1,13,8,11,7,2,3] [] [] t218843 = true := by
  dsimp only [t218843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225196_ok]
  decide +kernel
def t218842 : CertTree := (.conflictDup 0 3 6 10)
theorem t218842_ok : checkTreeNode 11 72 14 [4,6,13,1,0,8,11,7,2,3] [] [] t218842 = true := by
  decide +kernel
def t218841 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t218841_ok : checkTreeNode 11 72 14 [4,6,0,1,0,8,11,7,2,3] [13] [] t218841 = true := by
  decide +kernel
def t218840 : CertTree := (.conflictDup 1 4 7 10)
theorem t218840_ok : checkTreeNode 11 72 14 [4,6,11,1,8,0,7,13,2,3] [] [] t218840 = true := by
  decide +kernel
def t218839 : CertTree := (.conflictDup 2 5 5 7)
theorem t218839_ok : checkTreeNode 11 72 14 [4,6,11,1,8,13,7,0,2,3] [] [] t218839 = true := by
  decide +kernel
def t218838 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218838_ok : checkTreeNode 11 72 14 [4,6,11,1,8,0,7,0,2,3] [13] [] t218838 = true := by
  decide +kernel
def t218837 : CertTree := (.conflictDup 2 4 7 9)
theorem t218837_ok : checkTreeNode 11 72 14 [4,6,13,1,8,7,11,12,2,3] [] [] t218837 = true := by
  decide +kernel
def t218836 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t218836_ok : checkTreeNode 11 72 14 [4,6,0,1,8,7,11,12,2,3] [13] [] t218836 = true := by
  decide +kernel
def t218835 : CertTree := (.conflictDup 2 4 7 9)
theorem t218835_ok : checkTreeNode 11 72 14 [4,6,13,1,7,11,9,12,2,3] [] [] t218835 = true := by
  decide +kernel
def t218834 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218834_ok : checkTreeNode 11 72 14 [4,6,0,1,7,11,9,12,2,3] [13] [] t218834 = true := by
  decide +kernel
def t218627 : CertTree := (.branch false t225139 [(2,t225140)])
theorem t218627_ok : checkTreeNode 11 72 14 [3,2,0,1,8,12,11,7,6,4] [] [] t218627 = true := by
  dsimp only [t218627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225139_ok,t225140_ok]
  decide +kernel
def t218626 : CertTree := (.conflictDup 2 6 6 9)
theorem t218626_ok : checkTreeNode 11 72 14 [3,2,13,1,8,7,12,11,6,4] [] [] t218626 = true := by
  decide +kernel
def t218625 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218625_ok : checkTreeNode 11 72 14 [3,2,0,1,8,7,12,11,6,4] [13] [] t218625 = true := by
  decide +kernel
def t218624 : CertTree := (.conflictDup 0 3 7 9)
theorem t218624_ok : checkTreeNode 11 72 14 [3,2,13,1,7,9,11,12,6,4] [] [] t218624 = true := by
  decide +kernel
def t218623 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218623_ok : checkTreeNode 11 72 14 [3,2,0,1,7,9,11,12,6,4] [13] [] t218623 = true := by
  decide +kernel
def t204953 : CertTree := (.branch false t218841 [(2,t218842),(4,t218843)])
theorem t204953_ok : checkTreeNode 11 72 13 [4,6,0,1,0,8,11,7,2,3] [] [] t204953 = true := by
  dsimp only [t204953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218841_ok,t218842_ok,t218843_ok]
  decide +kernel
def t204952 : CertTree := (.conflictDup 3 6 6 10)
theorem t204952_ok : checkTreeNode 11 72 13 [4,6,0,1,12,8,7,9,2,3] [] [] t204952 = true := by
  decide +kernel
def t204951 : CertTree := (.conflictDup 1 3 6 9)
theorem t204951_ok : checkTreeNode 11 72 13 [4,6,12,1,0,8,7,9,2,3] [] [] t204951 = true := by
  decide +kernel
def t204950 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204950_ok : checkTreeNode 11 72 13 [4,6,0,1,0,8,7,9,2,3] [12] [] t204950 = true := by
  decide +kernel
def t204949 : CertTree := (.conflictDup 4 6 6 9)
theorem t204949_ok : checkTreeNode 11 72 13 [4,6,0,1,8,12,7,11,2,3] [] [] t204949 = true := by
  decide +kernel
def t204948 : CertTree := (.conflictDup 2 4 7 9)
theorem t204948_ok : checkTreeNode 11 72 13 [4,6,12,1,8,0,7,11,2,3] [] [] t204948 = true := by
  decide +kernel
def t204947 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204947_ok : checkTreeNode 11 72 13 [4,6,0,1,8,0,7,11,2,3] [12] [] t204947 = true := by
  decide +kernel
def t204946 : CertTree := (.conflictDup 4 6 6 8)
theorem t204946_ok : checkTreeNode 11 72 13 [4,6,0,1,8,11,7,12,2,3] [] [] t204946 = true := by
  decide +kernel
def t204945 : CertTree := (.conflictDup 1 3 5 7)
theorem t204945_ok : checkTreeNode 11 72 13 [4,6,12,1,8,11,7,0,2,3] [] [] t204945 = true := by
  decide +kernel
def t204944 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204944_ok : checkTreeNode 11 72 13 [4,6,0,1,8,11,7,0,2,3] [12] [] t204944 = true := by
  decide +kernel
def t204943 : CertTree := (.branch false t218838 [(5,t218839),(7,t218840)])
theorem t204943_ok : checkTreeNode 11 72 13 [4,6,11,1,8,0,7,0,2,3] [] [] t204943 = true := by
  dsimp only [t204943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218838_ok,t218839_ok,t218840_ok]
  decide +kernel
def t204942 : CertTree := (.conflictDup 4 6 6 9)
theorem t204942_ok : checkTreeNode 11 72 13 [4,6,0,1,12,7,8,9,2,3] [] [] t204942 = true := by
  decide +kernel
def t204941 : CertTree := (.conflictDup 0 3 6 10)
theorem t204941_ok : checkTreeNode 11 72 13 [4,6,12,1,0,7,8,9,2,3] [] [] t204941 = true := by
  decide +kernel
def t204940 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204940_ok : checkTreeNode 11 72 13 [4,6,0,1,0,7,8,9,2,3] [12] [] t204940 = true := by
  decide +kernel
def t204939 : CertTree := (.branch false t218836 [(2,t218837)])
theorem t204939_ok : checkTreeNode 11 72 13 [4,6,0,1,8,7,11,12,2,3] [] [] t204939 = true := by
  dsimp only [t204939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218836_ok,t218837_ok]
  decide +kernel
def t204938 : CertTree := (.conflictDup 1 3 5 7)
theorem t204938_ok : checkTreeNode 11 72 13 [4,6,12,1,8,7,11,0,2,3] [] [] t204938 = true := by
  decide +kernel
def t204937 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204937_ok : checkTreeNode 11 72 13 [4,6,0,1,8,7,11,0,2,3] [12] [] t204937 = true := by
  decide +kernel
def t204936 : CertTree := (.conflictDup 3 6 6 8)
theorem t204936_ok : checkTreeNode 11 72 13 [4,6,0,1,7,12,9,11,2,3] [] [] t204936 = true := by
  decide +kernel
def t204935 : CertTree := (.conflictDup 2 4 7 9)
theorem t204935_ok : checkTreeNode 11 72 13 [4,6,12,1,7,0,9,11,2,3] [] [] t204935 = true := by
  decide +kernel
def t204934 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204934_ok : checkTreeNode 11 72 13 [4,6,0,1,7,0,9,11,2,3] [12] [] t204934 = true := by
  decide +kernel
def t204933 : CertTree := (.branch false t218834 [(2,t218835)])
theorem t204933_ok : checkTreeNode 11 72 13 [4,6,0,1,7,11,9,12,2,3] [] [] t204933 = true := by
  dsimp only [t204933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218834_ok,t218835_ok]
  decide +kernel
def t204932 : CertTree := (.conflictDup 2 5 5 7)
theorem t204932_ok : checkTreeNode 11 72 13 [4,6,12,1,7,11,9,0,2,3] [] [] t204932 = true := by
  decide +kernel
def t204931 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204931_ok : checkTreeNode 11 72 13 [4,6,0,1,7,11,9,0,2,3] [12] [] t204931 = true := by
  decide +kernel
def t204930 : CertTree := (.conflictDup 3 6 7 10)
theorem t204930_ok : checkTreeNode 11 72 13 [4,6,0,1,7,9,11,12,2,3] [] [] t204930 = true := by
  decide +kernel
def t204929 : CertTree := (.conflictDup 2 5 5 7)
theorem t204929_ok : checkTreeNode 11 72 13 [4,6,12,1,7,9,11,0,2,3] [] [] t204929 = true := by
  decide +kernel
def t204928 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204928_ok : checkTreeNode 11 72 13 [4,6,0,1,7,9,11,0,2,3] [12] [] t204928 = true := by
  decide +kernel
def t204613 : CertTree := (.advance 7 9 t218627)
theorem t204613_ok : checkTreeNode 11 72 13 [3,2,0,1,8,12,11,7,6,4] [] [] t204613 = true := by
  dsimp only [t204613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218627_ok]
  decide +kernel
def t204612 : CertTree := (.conflictDup 0 3 7 10)
theorem t204612_ok : checkTreeNode 11 72 13 [3,2,12,1,8,0,11,7,6,4] [] [] t204612 = true := by
  decide +kernel
def t204611 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204611_ok : checkTreeNode 11 72 13 [3,2,0,1,8,0,11,7,6,4] [12] [] t204611 = true := by
  decide +kernel
def t204610 : CertTree := (.conflictDup 4 6 6 8)
theorem t204610_ok : checkTreeNode 11 72 13 [3,2,0,1,8,11,12,7,6,4] [] [] t204610 = true := by
  decide +kernel
def t204609 : CertTree := (.conflictDup 0 3 7 10)
theorem t204609_ok : checkTreeNode 11 72 13 [3,2,12,1,8,11,0,7,6,4] [] [] t204609 = true := by
  decide +kernel
def t204608 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t204608_ok : checkTreeNode 11 72 13 [3,2,0,1,8,11,0,7,6,4] [12] [] t204608 = true := by
  decide +kernel
def t204607 : CertTree := (.conflictDup 3 6 7 10)
theorem t204607_ok : checkTreeNode 11 72 13 [3,2,0,1,8,12,7,11,6,4] [] [] t204607 = true := by
  decide +kernel
def t204606 : CertTree := (.conflictDup 2 5 7 10)
theorem t204606_ok : checkTreeNode 11 72 13 [3,2,12,1,8,0,7,11,6,4] [] [] t204606 = true := by
  decide +kernel
def t204605 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204605_ok : checkTreeNode 11 72 13 [3,2,0,1,8,0,7,11,6,4] [12] [] t204605 = true := by
  decide +kernel
def t204604 : CertTree := (.conflictDup 5 7 7 9)
theorem t204604_ok : checkTreeNode 11 72 13 [3,2,0,1,8,11,7,12,6,4] [] [] t204604 = true := by
  decide +kernel
def t204603 : CertTree := (.conflictDup 0 4 5 7)
theorem t204603_ok : checkTreeNode 11 72 13 [3,2,12,1,8,11,7,0,6,4] [] [] t204603 = true := by
  decide +kernel
def t204602 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204602_ok : checkTreeNode 11 72 13 [3,2,0,1,8,11,7,0,6,4] [12] [] t204602 = true := by
  decide +kernel
def t204601 : CertTree := (.branch false t218625 [(2,t218626)])
theorem t204601_ok : checkTreeNode 11 72 13 [3,2,0,1,8,7,12,11,6,4] [] [] t204601 = true := by
  dsimp only [t204601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218625_ok,t218626_ok]
  decide +kernel
def t204600 : CertTree := (.conflictDup 2 5 7 10)
theorem t204600_ok : checkTreeNode 11 72 13 [3,2,12,1,8,7,0,11,6,4] [] [] t204600 = true := by
  decide +kernel
def t204599 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t204599_ok : checkTreeNode 11 72 13 [3,2,0,1,8,7,0,11,6,4] [12] [] t204599 = true := by
  decide +kernel
def t204598 : CertTree := (.conflictDup 5 7 7 9)
theorem t204598_ok : checkTreeNode 11 72 13 [3,2,0,1,8,7,11,12,6,4] [] [] t204598 = true := by
  decide +kernel
def t204597 : CertTree := (.conflictDup 0 4 5 7)
theorem t204597_ok : checkTreeNode 11 72 13 [3,2,12,1,8,7,11,0,6,4] [] [] t204597 = true := by
  decide +kernel
def t204596 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204596_ok : checkTreeNode 11 72 13 [3,2,0,1,8,7,11,0,6,4] [12] [] t204596 = true := by
  decide +kernel
def t204595 : CertTree := (.conflictDup 4 6 7 10)
theorem t204595_ok : checkTreeNode 11 72 13 [3,2,0,1,7,12,11,9,6,4] [] [] t204595 = true := by
  decide +kernel
def t204594 : CertTree := (.conflictDup 1 4 7 9)
theorem t204594_ok : checkTreeNode 11 72 13 [3,2,12,1,7,0,11,9,6,4] [] [] t204594 = true := by
  decide +kernel
def t204593 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204593_ok : checkTreeNode 11 72 13 [3,2,0,1,7,0,11,9,6,4] [12] [] t204593 = true := by
  decide +kernel
def t204592 : CertTree := (.conflictDup 5 7 7 10)
theorem t204592_ok : checkTreeNode 11 72 13 [3,2,0,1,7,12,9,11,6,4] [] [] t204592 = true := by
  decide +kernel
def t204591 : CertTree := (.conflictDup 0 3 7 9)
theorem t204591_ok : checkTreeNode 11 72 13 [3,2,12,1,7,0,9,11,6,4] [] [] t204591 = true := by
  decide +kernel
def t204590 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204590_ok : checkTreeNode 11 72 13 [3,2,0,1,7,0,9,11,6,4] [12] [] t204590 = true := by
  decide +kernel
def t204589 : CertTree := (.conflictDup 4 6 7 9)
theorem t204589_ok : checkTreeNode 11 72 13 [3,2,0,1,7,11,9,12,6,4] [] [] t204589 = true := by
  decide +kernel
def t204588 : CertTree := (.conflictDup 2 5 5 7)
theorem t204588_ok : checkTreeNode 11 72 13 [3,2,12,1,7,11,9,0,6,4] [] [] t204588 = true := by
  decide +kernel
def t204587 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204587_ok : checkTreeNode 11 72 13 [3,2,0,1,7,11,9,0,6,4] [12] [] t204587 = true := by
  decide +kernel
def t204586 : CertTree := (.branch false t218623 [(2,t218624)])
theorem t204586_ok : checkTreeNode 11 72 13 [3,2,0,1,7,9,11,12,6,4] [] [] t204586 = true := by
  dsimp only [t204586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218623_ok,t218624_ok]
  decide +kernel
def t204585 : CertTree := (.conflictDup 2 5 5 7)
theorem t204585_ok : checkTreeNode 11 72 13 [3,2,12,1,7,9,11,0,6,4] [] [] t204585 = true := by
  decide +kernel
def t204584 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204584_ok : checkTreeNode 11 72 13 [3,2,0,1,7,9,11,0,6,4] [12] [] t204584 = true := by
  decide +kernel
def t179780 : CertTree := (.conflictDup 3 5 7 9)
theorem t179780_ok : checkTreeNode 11 72 12 [4,0,6,1,11,8,9,10,2,3] [] [] t179780 = true := by
  decide +kernel
def t179779 : CertTree := (.conflictDup 0 2 7 10)
theorem t179779_ok : checkTreeNode 11 72 12 [4,11,6,1,0,8,9,10,2,3] [] [] t179779 = true := by
  decide +kernel
def t179778 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t179778_ok : checkTreeNode 11 72 12 [4,0,6,1,0,8,9,10,2,3] [11] [] t179778 = true := by
  decide +kernel
def t179777 : CertTree := (.advance 7 10 t204953)
theorem t179777_ok : checkTreeNode 11 72 12 [4,6,0,1,0,8,11,7,2,3] [] [] t179777 = true := by
  dsimp only [t179777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204953_ok]
  decide +kernel
def t179776 : CertTree := (.conflictDup 3 5 7 10)
theorem t179776_ok : checkTreeNode 11 72 12 [4,6,0,1,11,8,0,7,2,3] [] [] t179776 = true := by
  decide +kernel
def t179775 : CertTree := (.conflictDup 2 4 7 10)
theorem t179775_ok : checkTreeNode 11 72 12 [4,6,11,1,0,8,0,7,2,3] [] [] t179775 = true := by
  decide +kernel
def t179774 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t179774_ok : checkTreeNode 11 72 12 [4,6,0,1,0,8,0,7,2,3] [11] [] t179774 = true := by
  decide +kernel
def t179773 : CertTree := (.branch false t204950 [(2,t204951),(4,t204952)])
theorem t179773_ok : checkTreeNode 11 72 12 [4,6,0,1,0,8,7,9,2,3] [] [] t179773 = true := by
  dsimp only [t179773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204950_ok,t204951_ok,t204952_ok]
  decide +kernel
def t179772 : CertTree := (.branch false t204947 [(2,t204948),(5,t204949)])
theorem t179772_ok : checkTreeNode 11 72 12 [4,6,0,1,8,0,7,11,2,3] [] [] t179772 = true := by
  dsimp only [t179772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204947_ok,t204948_ok,t204949_ok]
  decide +kernel
def t179771 : CertTree := (.branch false t204944 [(2,t204945),(7,t204946)])
theorem t179771_ok : checkTreeNode 11 72 12 [4,6,0,1,8,11,7,0,2,3] [] [] t179771 = true := by
  dsimp only [t179771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204944_ok,t204945_ok,t204946_ok]
  decide +kernel
def t179770 : CertTree := (.advance 2 4 t204943)
theorem t179770_ok : checkTreeNode 11 72 12 [4,6,11,1,8,0,7,0,2,3] [] [] t179770 = true := by
  dsimp only [t179770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204943_ok]
  decide +kernel
def t179769 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t179769_ok : checkTreeNode 11 72 12 [4,6,0,1,8,0,7,0,2,3] [11] [] t179769 = true := by
  decide +kernel
def t179768 : CertTree := (.conflictDup 0 3 6 8)
theorem t179768_ok : checkTreeNode 11 72 12 [4,6,8,1,0,0,7,11,2,3] [] [] t179768 = true := by
  decide +kernel
def t179767 : CertTree := (.conflictDup 0 3 5 7)
theorem t179767_ok : checkTreeNode 11 72 12 [4,6,8,1,0,11,7,0,2,3] [] [] t179767 = true := by
  decide +kernel
def t179766 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c63143188),(1,p 0x318c)] [])
theorem t179766_ok : checkTreeNode 11 72 12 [4,6,8,1,11,0,7,0,2,3] [] [] t179766 = true := by
  decide +kernel
def t179765 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t179765_ok : checkTreeNode 11 72 12 [4,6,8,1,0,0,7,0,2,3] [11] [] t179765 = true := by
  decide +kernel
def t179764 : CertTree := (.branch false t204940 [(2,t204941),(4,t204942)])
theorem t179764_ok : checkTreeNode 11 72 12 [4,6,0,1,0,7,8,9,2,3] [] [] t179764 = true := by
  dsimp only [t179764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204940_ok,t204941_ok,t204942_ok]
  decide +kernel
def t179763 : CertTree := (.conflictDup 3 6 7 10)
theorem t179763_ok : checkTreeNode 11 72 12 [4,6,0,1,8,7,0,11,2,3] [] [] t179763 = true := by
  decide +kernel
def t179762 : CertTree := (.branch false t204937 [(2,t204938),(7,t204939)])
theorem t179762_ok : checkTreeNode 11 72 12 [4,6,0,1,8,7,11,0,2,3] [] [] t179762 = true := by
  dsimp only [t179762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204937_ok,t204938_ok,t204939_ok]
  decide +kernel
def t179761 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t179761_ok : checkTreeNode 11 72 12 [4,6,11,1,8,7,0,0,2,3] [] [] t179761 = true := by
  decide +kernel
def t179760 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t179760_ok : checkTreeNode 11 72 12 [4,6,0,1,8,7,0,0,2,3] [11] [] t179760 = true := by
  decide +kernel
def t179759 : CertTree := (.branch false t204934 [(2,t204935),(5,t204936)])
theorem t179759_ok : checkTreeNode 11 72 12 [4,6,0,1,7,0,9,11,2,3] [] [] t179759 = true := by
  dsimp only [t179759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204934_ok,t204935_ok,t204936_ok]
  decide +kernel
def t179758 : CertTree := (.branch false t204931 [(2,t204932),(7,t204933)])
theorem t179758_ok : checkTreeNode 11 72 12 [4,6,0,1,7,11,9,0,2,3] [] [] t179758 = true := by
  dsimp only [t179758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204931_ok,t204932_ok,t204933_ok]
  decide +kernel
def t179757 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t179757_ok : checkTreeNode 11 72 12 [4,6,11,1,7,0,9,0,2,3] [] [] t179757 = true := by
  decide +kernel
def t179756 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t179756_ok : checkTreeNode 11 72 12 [4,6,0,1,7,0,9,0,2,3] [11] [] t179756 = true := by
  decide +kernel
def t179755 : CertTree := (.conflictDup 4 6 7 10)
theorem t179755_ok : checkTreeNode 11 72 12 [4,6,0,1,7,9,0,11,2,3] [] [] t179755 = true := by
  decide +kernel
def t179754 : CertTree := (.branch false t204928 [(2,t204929),(7,t204930)])
theorem t179754_ok : checkTreeNode 11 72 12 [4,6,0,1,7,9,11,0,2,3] [] [] t179754 = true := by
  dsimp only [t179754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204928_ok,t204929_ok,t204930_ok]
  decide +kernel
def t179753 : CertTree := (.conflictDup 1 3 3 6)
theorem t179753_ok : checkTreeNode 11 72 12 [4,6,11,1,7,9,0,0,2,3] [] [] t179753 = true := by
  decide +kernel
def t179752 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t179752_ok : checkTreeNode 11 72 12 [4,6,0,1,7,9,0,0,2,3] [11] [] t179752 = true := by
  decide +kernel
def t179305 : CertTree := (.branch false t204611 [(2,t204612),(5,t204613)])
theorem t179305_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,11,7,6,4] [] [] t179305 = true := by
  dsimp only [t179305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204611_ok,t204612_ok,t204613_ok]
  decide +kernel
def t179304 : CertTree := (.branch false t204608 [(2,t204609),(6,t204610)])
theorem t179304_ok : checkTreeNode 11 72 12 [3,2,0,1,8,11,0,7,6,4] [] [] t179304 = true := by
  dsimp only [t179304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204608_ok,t204609_ok,t204610_ok]
  decide +kernel
def t179303 : CertTree := (.conflictDup 0 4 7 10)
theorem t179303_ok : checkTreeNode 11 72 12 [3,2,11,1,8,0,0,7,6,4] [] [] t179303 = true := by
  decide +kernel
def t179302 : CertTree := (.dual 10004 [(78,p 0x15549314498834618828c2),(310,p 0x154c731431882c418820c2),(620,p 0x154c631431882c418820c2),(310,p 0x1544631431882c418820c2),(232,p 0x1e68c628631020c6),(698,p 0x318c)] [])
theorem t179302_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,0,7,6,4] [11] [] t179302 = true := by
  decide +kernel
def t179301 : CertTree := (.conflictDup 3 6 6 9)
theorem t179301_ok : checkTreeNode 11 72 12 [3,2,0,1,11,9,7,8,6,4] [] [] t179301 = true := by
  decide +kernel
def t179300 : CertTree := (.conflictDup 1 4 7 9)
theorem t179300_ok : checkTreeNode 11 72 12 [3,2,11,1,0,9,7,8,6,4] [] [] t179300 = true := by
  decide +kernel
def t179299 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179299_ok : checkTreeNode 11 72 12 [3,2,0,1,0,9,7,8,6,4] [11] [] t179299 = true := by
  decide +kernel
def t179298 : CertTree := (.branch false t204605 [(2,t204606),(5,t204607)])
theorem t179298_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,7,11,6,4] [] [] t179298 = true := by
  dsimp only [t179298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204605_ok,t204606_ok,t204607_ok]
  decide +kernel
def t179297 : CertTree := (.branch false t204602 [(2,t204603),(7,t204604)])
theorem t179297_ok : checkTreeNode 11 72 12 [3,2,0,1,8,11,7,0,6,4] [] [] t179297 = true := by
  dsimp only [t179297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204602_ok,t204603_ok,t204604_ok]
  decide +kernel
def t179296 : CertTree := (.dual 5 [(1,p 0x1525071e318a)] [])
theorem t179296_ok : checkTreeNode 11 72 12 [3,2,11,1,8,0,7,0,6,4] [] [] t179296 = true := by
  decide +kernel
def t179295 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t179295_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,7,0,6,4] [11] [] t179295 = true := by
  decide +kernel
def t179294 : CertTree := (.conflictDup 4 6 7 10)
theorem t179294_ok : checkTreeNode 11 72 12 [3,2,0,1,11,7,9,8,6,4] [] [] t179294 = true := by
  decide +kernel
def t179293 : CertTree := (.conflictDup 1 4 7 9)
theorem t179293_ok : checkTreeNode 11 72 12 [3,2,11,1,0,7,9,8,6,4] [] [] t179293 = true := by
  decide +kernel
def t179292 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179292_ok : checkTreeNode 11 72 12 [3,2,0,1,0,7,9,8,6,4] [11] [] t179292 = true := by
  decide +kernel
def t179291 : CertTree := (.branch false t204599 [(2,t204600),(6,t204601)])
theorem t179291_ok : checkTreeNode 11 72 12 [3,2,0,1,8,7,0,11,6,4] [] [] t179291 = true := by
  dsimp only [t179291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204599_ok,t204600_ok,t204601_ok]
  decide +kernel
def t179290 : CertTree := (.branch false t204596 [(2,t204597),(7,t204598)])
theorem t179290_ok : checkTreeNode 11 72 12 [3,2,0,1,8,7,11,0,6,4] [] [] t179290 = true := by
  dsimp only [t179290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204596_ok,t204597_ok,t204598_ok]
  decide +kernel
def t179289 : CertTree := (.conflictDup 0 3 3 6)
theorem t179289_ok : checkTreeNode 11 72 12 [3,2,11,1,8,7,0,0,6,4] [] [] t179289 = true := by
  decide +kernel
def t179288 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t179288_ok : checkTreeNode 11 72 12 [3,2,0,1,8,7,0,0,6,4] [11] [] t179288 = true := by
  decide +kernel
def t179287 : CertTree := (.branch false t204593 [(2,t204594),(5,t204595)])
theorem t179287_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,11,9,6,4] [] [] t179287 = true := by
  dsimp only [t179287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204593_ok,t204594_ok,t204595_ok]
  decide +kernel
def t179286 : CertTree := (.conflictDup 3 6 7 10)
theorem t179286_ok : checkTreeNode 11 72 12 [3,2,0,1,7,11,0,9,6,4] [] [] t179286 = true := by
  decide +kernel
def t179285 : CertTree := (.conflictDup 2 5 7 10)
theorem t179285_ok : checkTreeNode 11 72 12 [3,2,11,1,7,0,0,9,6,4] [] [] t179285 = true := by
  decide +kernel
def t179284 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t179284_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,0,9,6,4] [11] [] t179284 = true := by
  decide +kernel
def t179283 : CertTree := (.branch false t204590 [(2,t204591),(5,t204592)])
theorem t179283_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,9,11,6,4] [] [] t179283 = true := by
  dsimp only [t179283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204590_ok,t204591_ok,t204592_ok]
  decide +kernel
def t179282 : CertTree := (.branch false t204587 [(2,t204588),(7,t204589)])
theorem t179282_ok : checkTreeNode 11 72 12 [3,2,0,1,7,11,9,0,6,4] [] [] t179282 = true := by
  dsimp only [t179282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204587_ok,t204588_ok,t204589_ok]
  decide +kernel
def t179281 : CertTree := (.dual 5 [(1,p 0x1525071e318a)] [])
theorem t179281_ok : checkTreeNode 11 72 12 [3,2,11,1,7,0,9,0,6,4] [] [] t179281 = true := by
  decide +kernel
def t179280 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t179280_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,9,0,6,4] [11] [] t179280 = true := by
  decide +kernel
def t179279 : CertTree := (.conflictDup 3 6 7 9)
theorem t179279_ok : checkTreeNode 11 72 12 [3,2,0,1,7,9,0,11,6,4] [] [] t179279 = true := by
  decide +kernel
def t179278 : CertTree := (.branch false t204584 [(2,t204585),(7,t204586)])
theorem t179278_ok : checkTreeNode 11 72 12 [3,2,0,1,7,9,11,0,6,4] [] [] t179278 = true := by
  dsimp only [t179278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204584_ok,t204585_ok,t204586_ok]
  decide +kernel
def t179277 : CertTree := (.conflictDup 0 3 4 6)
theorem t179277_ok : checkTreeNode 11 72 12 [3,2,11,1,7,9,0,0,6,4] [] [] t179277 = true := by
  decide +kernel
def t179276 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t179276_ok : checkTreeNode 11 72 12 [3,2,0,1,7,9,0,0,6,4] [11] [] t179276 = true := by
  decide +kernel
def t146032 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t146032_ok : checkTreeNode 11 72 11 [4,0,6,1,0,9,8,10,2,3] [] [] t146032 = true := by
  decide +kernel
def t146031 : CertTree := (.conflictDup 2 5 5 7)
theorem t146031_ok : checkTreeNode 11 72 11 [4,0,6,1,10,9,8,0,2,3] [] [] t146031 = true := by
  decide +kernel
def t146030 : CertTree := (.conflictDup 1 4 5 7)
theorem t146030_ok : checkTreeNode 11 72 11 [4,10,6,1,0,9,8,0,2,3] [] [] t146030 = true := by
  decide +kernel
def t146029 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146029_ok : checkTreeNode 11 72 11 [4,0,6,1,0,9,8,0,2,3] [10] [] t146029 = true := by
  decide +kernel
def t146028 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t146028_ok : checkTreeNode 11 72 11 [4,0,6,1,0,8,10,9,2,3] [] [] t146028 = true := by
  decide +kernel
def t146027 : CertTree := (.conflictDup 3 5 7 9)
theorem t146027_ok : checkTreeNode 11 72 11 [4,0,6,1,10,8,0,9,2,3] [] [] t146027 = true := by
  decide +kernel
def t146026 : CertTree := (.conflictDup 0 2 7 10)
theorem t146026_ok : checkTreeNode 11 72 11 [4,10,6,1,0,8,0,9,2,3] [] [] t146026 = true := by
  decide +kernel
def t146025 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146025_ok : checkTreeNode 11 72 11 [4,0,6,1,0,8,0,9,2,3] [10] [] t146025 = true := by
  decide +kernel
def t146024 : CertTree := (.branch false t179778 [(1,t179779),(4,t179780)])
theorem t146024_ok : checkTreeNode 11 72 11 [4,0,6,1,0,8,9,10,2,3] [] [] t146024 = true := by
  dsimp only [t146024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179778_ok,t179779_ok,t179780_ok]
  decide +kernel
def t146023 : CertTree := (.conflictDup 2 5 5 7)
theorem t146023_ok : checkTreeNode 11 72 11 [4,0,6,1,10,8,9,0,2,3] [] [] t146023 = true := by
  decide +kernel
def t146022 : CertTree := (.conflictDup 1 4 5 7)
theorem t146022_ok : checkTreeNode 11 72 11 [4,10,6,1,0,8,9,0,2,3] [] [] t146022 = true := by
  decide +kernel
def t146021 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146021_ok : checkTreeNode 11 72 11 [4,0,6,1,0,8,9,0,2,3] [10] [] t146021 = true := by
  decide +kernel
def t146020 : CertTree := (.branch false t179774 [(2,t179775),(4,t179776),(6,t179777)])
theorem t146020_ok : checkTreeNode 11 72 11 [4,6,0,1,0,8,0,7,2,3] [] [] t146020 = true := by
  dsimp only [t146020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179774_ok,t179775_ok,t179776_ok,t179777_ok]
  decide +kernel
def t146019 : CertTree := (.advance 7 9 t179773)
theorem t146019_ok : checkTreeNode 11 72 11 [4,6,0,1,0,8,7,9,2,3] [] [] t146019 = true := by
  dsimp only [t146019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179773_ok]
  decide +kernel
def t146018 : CertTree := (.branch false t179769 [(2,t179770),(5,t179771),(7,t179772)])
theorem t146018_ok : checkTreeNode 11 72 11 [4,6,0,1,8,0,7,0,2,3] [] [] t146018 = true := by
  dsimp only [t146018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179769_ok,t179770_ok,t179771_ok,t179772_ok]
  decide +kernel
def t146017 : CertTree := (.branch false t179765 [(4,t179766),(5,t179767),(7,t179768)])
theorem t146017_ok : checkTreeNode 11 72 11 [4,6,8,1,0,0,7,0,2,3] [] [] t146017 = true := by
  dsimp only [t146017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179765_ok,t179766_ok,t179767_ok,t179768_ok]
  decide +kernel
def t146016 : CertTree := (.advance 7 9 t179764)
theorem t146016_ok : checkTreeNode 11 72 11 [4,6,0,1,0,7,8,9,2,3] [] [] t146016 = true := by
  dsimp only [t146016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179764_ok]
  decide +kernel
def t146015 : CertTree := (.branch false t179760 [(2,t179761),(6,t179762),(7,t179763)])
theorem t146015_ok : checkTreeNode 11 72 11 [4,6,0,1,8,7,0,0,2,3] [] [] t146015 = true := by
  dsimp only [t146015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179760_ok,t179761_ok,t179762_ok,t179763_ok]
  decide +kernel
def t146014 : CertTree := (.branch false t179756 [(2,t179757),(5,t179758),(7,t179759)])
theorem t146014_ok : checkTreeNode 11 72 11 [4,6,0,1,7,0,9,0,2,3] [] [] t146014 = true := by
  dsimp only [t146014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179756_ok,t179757_ok,t179758_ok,t179759_ok]
  decide +kernel
def t146013 : CertTree := (.branch false t179752 [(2,t179753),(6,t179754),(7,t179755)])
theorem t146013_ok : checkTreeNode 11 72 11 [4,6,0,1,7,9,0,0,2,3] [] [] t146013 = true := by
  dsimp only [t146013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179752_ok,t179753_ok,t179754_ok,t179755_ok]
  decide +kernel
def t145477 : CertTree := (.branch false t179302 [(2,t179303),(5,t179304),(6,t179305)])
theorem t145477_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,0,7,6,4] [] [] t145477 = true := by
  dsimp only [t145477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179302_ok,t179303_ok,t179304_ok,t179305_ok]
  decide +kernel
def t145476 : CertTree := (.branch false t179299 [(2,t179300),(4,t179301)])
theorem t145476_ok : checkTreeNode 11 72 11 [3,2,0,1,0,9,7,8,6,4] [] [] t145476 = true := by
  dsimp only [t145476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179299_ok,t179300_ok,t179301_ok]
  decide +kernel
def t145475 : CertTree := (.branch false t179295 [(2,t179296),(5,t179297),(7,t179298)])
theorem t145475_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,7,0,6,4] [] [] t145475 = true := by
  dsimp only [t145475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179295_ok,t179296_ok,t179297_ok,t179298_ok]
  decide +kernel
def t145474 : CertTree := (.branch false t179292 [(2,t179293),(4,t179294)])
theorem t145474_ok : checkTreeNode 11 72 11 [3,2,0,1,0,7,9,8,6,4] [] [] t145474 = true := by
  dsimp only [t145474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179292_ok,t179293_ok,t179294_ok]
  decide +kernel
def t145473 : CertTree := (.branch false t179288 [(2,t179289),(6,t179290),(7,t179291)])
theorem t145473_ok : checkTreeNode 11 72 11 [3,2,0,1,8,7,0,0,6,4] [] [] t145473 = true := by
  dsimp only [t145473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179288_ok,t179289_ok,t179290_ok,t179291_ok]
  decide +kernel
def t145472 : CertTree := (.branch false t179284 [(2,t179285),(5,t179286),(6,t179287)])
theorem t145472_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,0,9,6,4] [] [] t145472 = true := by
  dsimp only [t145472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179284_ok,t179285_ok,t179286_ok,t179287_ok]
  decide +kernel
def t145471 : CertTree := (.branch false t179280 [(2,t179281),(5,t179282),(7,t179283)])
theorem t145471_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,9,0,6,4] [] [] t145471 = true := by
  dsimp only [t145471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179280_ok,t179281_ok,t179282_ok,t179283_ok]
  decide +kernel
def t145470 : CertTree := (.branch false t179276 [(2,t179277),(6,t179278),(7,t179279)])
theorem t145470_ok : checkTreeNode 11 72 11 [3,2,0,1,7,9,0,0,6,4] [] [] t145470 = true := by
  dsimp only [t145470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179276_ok,t179277_ok,t179278_ok,t179279_ok]
  decide +kernel
def t106921 : CertTree := (.dual 10004 [(556,p 0xa9e394818a3122082),(1111,p 0x79a314814a3122082)] [])
theorem t106921_ok : checkTreeNode 11 72 10 [4,0,6,1,0,0,8,9,2,3] [] [] t106921 = true := by
  decide +kernel
def t106920 : CertTree := (.branch false t146029 [(1,t146030),(4,t146031),(7,t146032)])
theorem t106920_ok : checkTreeNode 11 72 10 [4,0,6,1,0,9,8,0,2,3] [] [] t106920 = true := by
  dsimp only [t106920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146029_ok,t146030_ok,t146031_ok,t146032_ok]
  decide +kernel
def t106919 : CertTree := (.dual 20 [(1,p 0x2a520e4c7314398818c3162082),(1,p 0x2a520e3c7314398818c3162082),(1,p 0x1529071e318a18c4122082)] [])
theorem t106919_ok : checkTreeNode 11 72 10 [4,0,6,1,9,0,8,0,2,3] [] [] t106919 = true := by
  decide +kernel
def t106918 : CertTree := (.dual 5 [(1,p 0xa92838f3462902946)] [])
theorem t106918_ok : checkTreeNode 11 72 10 [4,9,6,1,0,0,8,0,2,3] [] [] t106918 = true := by
  decide +kernel
def t106917 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t106917_ok : checkTreeNode 11 72 10 [4,0,6,1,0,0,8,0,2,3] [9] [] t106917 = true := by
  decide +kernel
def t106916 : CertTree := (.branch false t146025 [(1,t146026),(4,t146027),(6,t146028)])
theorem t106916_ok : checkTreeNode 11 72 10 [4,0,6,1,0,8,0,9,2,3] [] [] t106916 = true := by
  dsimp only [t106916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146025_ok,t146026_ok,t146027_ok,t146028_ok]
  decide +kernel
def t106915 : CertTree := (.branch false t146021 [(1,t146022),(4,t146023),(7,t146024)])
theorem t106915_ok : checkTreeNode 11 72 10 [4,0,6,1,0,8,9,0,2,3] [] [] t106915 = true := by
  dsimp only [t106915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146021_ok,t146022_ok,t146023_ok,t146024_ok]
  decide +kernel
def t106914 : CertTree := (.dual 20 [(2,p 0x1554839839ca1ce4162082),(1,p 0x5531ce6122082),(1,p 0x4210)] [])
theorem t106914_ok : checkTreeNode 11 72 10 [4,0,6,1,9,8,0,0,2,3] [] [] t106914 = true := by
  decide +kernel
def t106913 : CertTree := (.dual 5 [(1,p 0xaa639cc3462902946)] [])
theorem t106913_ok : checkTreeNode 11 72 10 [4,9,6,1,0,8,0,0,2,3] [] [] t106913 = true := by
  decide +kernel
def t106912 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106912_ok : checkTreeNode 11 72 10 [4,0,6,1,0,8,0,0,2,3] [9] [] t106912 = true := by
  decide +kernel
def t106911 : CertTree := (.advance 0 2 t146020)
theorem t106911_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,0,7,2,3] [] [] t106911 = true := by
  dsimp only [t106911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146020_ok]
  decide +kernel
def t106910 : CertTree := (.advance 0 2 t146019)
theorem t106910_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,7,9,2,3] [] [] t106910 = true := by
  dsimp only [t106910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146019_ok]
  decide +kernel
def t106909 : CertTree := (.conflictDup 0 2 3 5)
theorem t106909_ok : checkTreeNode 11 72 10 [4,6,0,1,9,8,7,0,2,3] [] [] t106909 = true := by
  decide +kernel
def t106908 : CertTree := (.conflictDup 1 3 5 7)
theorem t106908_ok : checkTreeNode 11 72 10 [4,6,9,1,0,8,7,0,2,3] [] [] t106908 = true := by
  decide +kernel
def t106907 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106907_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,7,0,2,3] [9] [] t106907 = true := by
  decide +kernel
def t106906 : CertTree := (.advance 0 2 t146018)
theorem t106906_ok : checkTreeNode 11 72 10 [4,6,0,1,8,0,7,0,2,3] [] [] t106906 = true := by
  dsimp only [t106906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146018_ok]
  decide +kernel
def t106905 : CertTree := (.advance 0 2 t146017)
theorem t106905_ok : checkTreeNode 11 72 10 [4,6,8,1,0,0,7,0,2,3] [] [] t106905 = true := by
  dsimp only [t106905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146017_ok]
  decide +kernel
def t106904 : CertTree := (.advance 0 2 t146016)
theorem t106904_ok : checkTreeNode 11 72 10 [4,6,0,1,0,7,8,9,2,3] [] [] t106904 = true := by
  dsimp only [t106904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146016_ok]
  decide +kernel
def t106903 : CertTree := (.conflictDup 0 2 3 5)
theorem t106903_ok : checkTreeNode 11 72 10 [4,6,0,1,9,7,8,0,2,3] [] [] t106903 = true := by
  decide +kernel
def t106902 : CertTree := (.conflictDup 1 3 5 7)
theorem t106902_ok : checkTreeNode 11 72 10 [4,6,9,1,0,7,8,0,2,3] [] [] t106902 = true := by
  decide +kernel
def t106901 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106901_ok : checkTreeNode 11 72 10 [4,6,0,1,0,7,8,0,2,3] [9] [] t106901 = true := by
  decide +kernel
def t106900 : CertTree := (.advance 0 2 t146015)
theorem t106900_ok : checkTreeNode 11 72 10 [4,6,0,1,8,7,0,0,2,3] [] [] t106900 = true := by
  dsimp only [t106900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146015_ok]
  decide +kernel
def t106899 : CertTree := (.dual 2 [(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t106899_ok : checkTreeNode 11 72 10 [4,6,0,1,7,0,0,9,2,3] [] [] t106899 = true := by
  decide +kernel
def t106898 : CertTree := (.advance 0 2 t146014)
theorem t106898_ok : checkTreeNode 11 72 10 [4,6,0,1,7,0,9,0,2,3] [] [] t106898 = true := by
  dsimp only [t106898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146014_ok]
  decide +kernel
def t106897 : CertTree := (.advance 0 2 t146013)
theorem t106897_ok : checkTreeNode 11 72 10 [4,6,0,1,7,9,0,0,2,3] [] [] t106897 = true := by
  dsimp only [t106897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146013_ok]
  decide +kernel
def t106896 : CertTree := (.conflictDup 0 2 2 4)
theorem t106896_ok : checkTreeNode 11 72 10 [4,6,9,1,7,0,0,0,2,3] [] [] t106896 = true := by
  decide +kernel
def t106895 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106895_ok : checkTreeNode 11 72 10 [4,6,0,1,7,0,0,0,2,3] [9] [] t106895 = true := by
  decide +kernel
def t106267 : CertTree := (.conflictDup 5 7 7 10)
theorem t106267_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,8,7,6,4] [] [] t106267 = true := by
  decide +kernel
def t106266 : CertTree := (.conflictDup 3 5 8 10)
theorem t106266_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,8,7,6,4] [] [] t106266 = true := by
  decide +kernel
def t106265 : CertTree := (.conflictDup 2 4 8 10)
theorem t106265_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,8,7,6,4] [] [] t106265 = true := by
  decide +kernel
def t106264 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106264_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,8,7,6,4] [9] [] t106264 = true := by
  decide +kernel
def t106263 : CertTree := (.conflictDup 5 7 7 10)
theorem t106263_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,9,7,6,4] [] [] t106263 = true := by
  decide +kernel
def t106262 : CertTree := (.conflictDup 3 5 8 10)
theorem t106262_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,0,7,6,4] [] [] t106262 = true := by
  decide +kernel
def t106261 : CertTree := (.conflictDup 2 4 8 10)
theorem t106261_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,0,7,6,4] [] [] t106261 = true := by
  decide +kernel
def t106260 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106260_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,0,7,6,4] [9] [] t106260 = true := by
  decide +kernel
def t106259 : CertTree := (.advance 8 10 t145477)
theorem t106259_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,0,7,6,4] [] [] t106259 = true := by
  dsimp only [t106259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145477_ok]
  decide +kernel
def t106258 : CertTree := (.advance 8 10 t145476)
theorem t106258_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,7,8,6,4] [] [] t106258 = true := by
  dsimp only [t106258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145476_ok]
  decide +kernel
def t106257 : CertTree := (.conflictDup 3 5 8 10)
theorem t106257_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,7,8,6,4] [] [] t106257 = true := by
  decide +kernel
def t106256 : CertTree := (.conflictDup 2 4 8 10)
theorem t106256_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,7,8,6,4] [] [] t106256 = true := by
  decide +kernel
def t106255 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106255_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,7,8,6,4] [9] [] t106255 = true := by
  decide +kernel
def t106254 : CertTree := (.conflictDup 5 7 7 9)
theorem t106254_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,7,9,6,4] [] [] t106254 = true := by
  decide +kernel
def t106253 : CertTree := (.conflictDup 3 5 8 10)
theorem t106253_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,7,0,6,4] [] [] t106253 = true := by
  decide +kernel
def t106252 : CertTree := (.conflictDup 2 4 8 10)
theorem t106252_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,7,0,6,4] [] [] t106252 = true := by
  decide +kernel
def t106251 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106251_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,7,0,6,4] [9] [] t106251 = true := by
  decide +kernel
def t106250 : CertTree := (.advance 8 10 t145475)
theorem t106250_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,7,0,6,4] [] [] t106250 = true := by
  dsimp only [t106250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145475_ok]
  decide +kernel
def t106249 : CertTree := (.advance 8 10 t145474)
theorem t106249_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,9,8,6,4] [] [] t106249 = true := by
  dsimp only [t106249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145474_ok]
  decide +kernel
def t106248 : CertTree := (.conflictDup 3 5 8 10)
theorem t106248_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,0,8,6,4] [] [] t106248 = true := by
  decide +kernel
def t106247 : CertTree := (.conflictDup 2 4 8 10)
theorem t106247_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,0,8,6,4] [] [] t106247 = true := by
  decide +kernel
def t106246 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106246_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,0,8,6,4] [9] [] t106246 = true := by
  decide +kernel
def t106245 : CertTree := (.conflictDup 5 7 7 9)
theorem t106245_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,8,9,6,4] [] [] t106245 = true := by
  decide +kernel
def t106244 : CertTree := (.conflictDup 3 5 8 10)
theorem t106244_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,8,0,6,4] [] [] t106244 = true := by
  decide +kernel
def t106243 : CertTree := (.conflictDup 2 4 8 10)
theorem t106243_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,8,0,6,4] [] [] t106243 = true := by
  decide +kernel
def t106242 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106242_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,8,0,6,4] [9] [] t106242 = true := by
  decide +kernel
def t106241 : CertTree := (.advance 8 10 t145473)
theorem t106241_ok : checkTreeNode 11 72 10 [3,2,0,1,8,7,0,0,6,4] [] [] t106241 = true := by
  dsimp only [t106241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145473_ok]
  decide +kernel
def t106240 : CertTree := (.advance 8 10 t145472)
theorem t106240_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,0,9,6,4] [] [] t106240 = true := by
  dsimp only [t106240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145472_ok]
  decide +kernel
def t106239 : CertTree := (.advance 8 10 t145471)
theorem t106239_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,9,0,6,4] [] [] t106239 = true := by
  dsimp only [t106239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145471_ok]
  decide +kernel
def t106238 : CertTree := (.advance 8 10 t145470)
theorem t106238_ok : checkTreeNode 11 72 10 [3,2,0,1,7,9,0,0,6,4] [] [] t106238 = true := by
  dsimp only [t106238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145470_ok]
  decide +kernel
def t106237 : CertTree := (.conflictDup 2 4 8 10)
theorem t106237_ok : checkTreeNode 11 72 10 [3,2,9,1,7,0,0,0,6,4] [] [] t106237 = true := by
  decide +kernel
def t106236 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106236_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,0,0,6,4] [9] [] t106236 = true := by
  decide +kernel
def t67593 : CertTree := (.dual 10002 [(238,p 0x2aa9e394818a3122082),(1429,p 0x2a79a314814a3122082),(476,p 0x1e6962948)] [])
theorem t67593_ok : checkTreeNode 11 72 9 [4,0,6,1,0,0,0,8,2,3] [] [] t67593 = true := by
  decide +kernel
def t67592 : CertTree := (.branch false t106917 [(1,t106918),(4,t106919),(5,t106920),(7,t106921)])
theorem t67592_ok : checkTreeNode 11 72 9 [4,0,6,1,0,0,8,0,2,3] [] [] t67592 = true := by
  dsimp only [t67592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106917_ok,t106918_ok,t106919_ok,t106920_ok,t106921_ok]
  decide +kernel
def t67591 : CertTree := (.branch false t106912 [(1,t106913),(4,t106914),(6,t106915),(7,t106916)])
theorem t67591_ok : checkTreeNode 11 72 9 [4,0,6,1,0,8,0,0,2,3] [] [] t67591 = true := by
  dsimp only [t67591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106912_ok,t106913_ok,t106914_ok,t106915_ok,t106916_ok]
  decide +kernel
def t67590 : CertTree := (.dual 9999 [(667,p 0x5553c7314398818c3162882),(666,p 0x5553c6314318818c3162082),(2000,p 0x89e318c)] [])
theorem t67590_ok : checkTreeNode 11 72 9 [4,0,6,1,8,0,0,0,2,3] [] [] t67590 = true := by
  decide +kernel
def t67589 : CertTree := (.dual 5 [(1,p 0x154cf3462902946),(1,p 0x1e318c)] [])
theorem t67589_ok : checkTreeNode 11 72 9 [4,8,6,1,0,0,0,0,2,3] [] [] t67589 = true := by
  decide +kernel
def t67588 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t67588_ok : checkTreeNode 11 72 9 [4,0,6,1,0,0,0,0,2,3] [8] [] t67588 = true := by
  decide +kernel
def t67587 : CertTree := (.dual 2 [(1,p 0xd2c529020c6),(1,p 0x318c)] [])
theorem t67587_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,8,7,2,3] [] [] t67587 = true := by
  decide +kernel
def t67586 : CertTree := (.advance 7 9 t106911)
theorem t67586_ok : checkTreeNode 11 72 9 [4,6,0,1,0,8,0,7,2,3] [] [] t67586 = true := by
  dsimp only [t67586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106911_ok]
  decide +kernel
def t67585 : CertTree := (.conflictDup 3 5 7 9)
theorem t67585_ok : checkTreeNode 11 72 9 [4,6,0,1,8,0,0,7,2,3] [] [] t67585 = true := by
  decide +kernel
def t67584 : CertTree := (.conflictDup 2 4 7 9)
theorem t67584_ok : checkTreeNode 11 72 9 [4,6,8,1,0,0,0,7,2,3] [] [] t67584 = true := by
  decide +kernel
def t67583 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t67583_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,0,7,2,3] [8] [] t67583 = true := by
  decide +kernel
def t67582 : CertTree := (.conflictDup 0 2 7 9)
theorem t67582_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,7,8,2,3] [] [] t67582 = true := by
  decide +kernel
def t67581 : CertTree := (.branch false t106907 [(2,t106908),(4,t106909),(7,t106910)])
theorem t67581_ok : checkTreeNode 11 72 9 [4,6,0,1,0,8,7,0,2,3] [] [] t67581 = true := by
  dsimp only [t67581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106907_ok,t106908_ok,t106909_ok,t106910_ok]
  decide +kernel
def t67580 : CertTree := (.advance 3 5 t106906)
theorem t67580_ok : checkTreeNode 11 72 9 [4,6,0,1,8,0,7,0,2,3] [] [] t67580 = true := by
  dsimp only [t67580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106906_ok]
  decide +kernel
def t67579 : CertTree := (.advance 2 4 t106905)
theorem t67579_ok : checkTreeNode 11 72 9 [4,6,8,1,0,0,7,0,2,3] [] [] t67579 = true := by
  dsimp only [t67579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106905_ok]
  decide +kernel
def t67578 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67578_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,7,0,2,3] [8] [] t67578 = true := by
  decide +kernel
def t67577 : CertTree := (.conflictDup 0 2 7 9)
theorem t67577_ok : checkTreeNode 11 72 9 [4,6,0,1,0,7,0,8,2,3] [] [] t67577 = true := by
  decide +kernel
def t67576 : CertTree := (.branch false t106901 [(2,t106902),(4,t106903),(7,t106904)])
theorem t67576_ok : checkTreeNode 11 72 9 [4,6,0,1,0,7,8,0,2,3] [] [] t67576 = true := by
  dsimp only [t67576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106901_ok,t106902_ok,t106903_ok,t106904_ok]
  decide +kernel
def t67575 : CertTree := (.advance 3 5 t106900)
theorem t67575_ok : checkTreeNode 11 72 9 [4,6,0,1,8,7,0,0,2,3] [] [] t67575 = true := by
  dsimp only [t67575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106900_ok]
  decide +kernel
def t67574 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t67574_ok : checkTreeNode 11 72 9 [4,6,8,1,0,7,0,0,2,3] [] [] t67574 = true := by
  decide +kernel
def t67573 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67573_ok : checkTreeNode 11 72 9 [4,6,0,1,0,7,0,0,2,3] [8] [] t67573 = true := by
  decide +kernel
def t67572 : CertTree := (.branch false t106895 [(2,t106896),(5,t106897),(6,t106898),(7,t106899)])
theorem t67572_ok : checkTreeNode 11 72 9 [4,6,0,1,7,0,0,0,2,3] [] [] t67572 = true := by
  dsimp only [t67572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106895_ok,t106896_ok,t106897_ok,t106898_ok,t106899_ok]
  decide +kernel
def t67000 : CertTree := (.branch false t106264 [(2,t106265),(4,t106266),(5,t106267)])
theorem t67000_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,8,7,6,4] [] [] t67000 = true := by
  dsimp only [t67000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106264_ok,t106265_ok,t106266_ok,t106267_ok]
  decide +kernel
def t66999 : CertTree := (.branch false t106260 [(2,t106261),(4,t106262),(6,t106263)])
theorem t66999_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,0,7,6,4] [] [] t66999 = true := by
  dsimp only [t66999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106260_ok,t106261_ok,t106262_ok,t106263_ok]
  decide +kernel
def t66998 : CertTree := (.advance 3 5 t106259)
theorem t66998_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,0,7,6,4] [] [] t66998 = true := by
  dsimp only [t66998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106259_ok]
  decide +kernel
def t66997 : CertTree := (.conflictDup 1 3 8 10)
theorem t66997_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,0,7,6,4] [] [] t66997 = true := by
  decide +kernel
def t66996 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66996_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,0,7,6,4] [8] [] t66996 = true := by
  decide +kernel
def t66995 : CertTree := (.branch false t106255 [(2,t106256),(4,t106257),(5,t106258)])
theorem t66995_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,7,8,6,4] [] [] t66995 = true := by
  dsimp only [t66995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106255_ok,t106256_ok,t106257_ok,t106258_ok]
  decide +kernel
def t66994 : CertTree := (.branch false t106251 [(2,t106252),(4,t106253),(7,t106254)])
theorem t66994_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,7,0,6,4] [] [] t66994 = true := by
  dsimp only [t66994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106251_ok,t106252_ok,t106253_ok,t106254_ok]
  decide +kernel
def t66993 : CertTree := (.advance 3 5 t106250)
theorem t66993_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,7,0,6,4] [] [] t66993 = true := by
  dsimp only [t66993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106250_ok]
  decide +kernel
def t66992 : CertTree := (.conflictDup 1 3 8 10)
theorem t66992_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,7,0,6,4] [] [] t66992 = true := by
  decide +kernel
def t66991 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66991_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,7,0,6,4] [8] [] t66991 = true := by
  decide +kernel
def t66990 : CertTree := (.branch false t106246 [(2,t106247),(4,t106248),(6,t106249)])
theorem t66990_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,8,6,4] [] [] t66990 = true := by
  dsimp only [t66990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106246_ok,t106247_ok,t106248_ok,t106249_ok]
  decide +kernel
def t66989 : CertTree := (.branch false t106242 [(2,t106243),(4,t106244),(7,t106245)])
theorem t66989_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,8,0,6,4] [] [] t66989 = true := by
  dsimp only [t66989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106242_ok,t106243_ok,t106244_ok,t106245_ok]
  decide +kernel
def t66988 : CertTree := (.advance 3 5 t106241)
theorem t66988_ok : checkTreeNode 11 72 9 [3,2,0,1,8,7,0,0,6,4] [] [] t66988 = true := by
  dsimp only [t66988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106241_ok]
  decide +kernel
def t66987 : CertTree := (.conflictDup 1 3 8 10)
theorem t66987_ok : checkTreeNode 11 72 9 [3,2,8,1,0,7,0,0,6,4] [] [] t66987 = true := by
  decide +kernel
def t66986 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66986_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,0,6,4] [8] [] t66986 = true := by
  decide +kernel
def t66985 : CertTree := (.branch false t106236 [(2,t106237),(5,t106238),(6,t106239),(7,t106240)])
theorem t66985_ok : checkTreeNode 11 72 9 [3,2,0,1,7,0,0,0,6,4] [] [] t66985 = true := by
  dsimp only [t66985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106236_ok,t106237_ok,t106238_ok,t106239_ok,t106240_ok]
  decide +kernel
def t36144 : CertTree := (.branch false t67588 [(1,t67589),(4,t67590),(5,t67591),(6,t67592),(7,t67593)])
theorem t36144_ok : checkTreeNode 11 72 8 [4,0,6,1,0,0,0,0,2,3] [] [] t36144 = true := by
  dsimp only [t36144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67588_ok,t67589_ok,t67590_ok,t67591_ok,t67592_ok,t67593_ok]
  decide +kernel
def t36143 : CertTree := (.branch false t67583 [(2,t67584),(4,t67585),(5,t67586),(6,t67587)])
theorem t36143_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,0,7,2,3] [] [] t36143 = true := by
  dsimp only [t36143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67583_ok,t67584_ok,t67585_ok,t67586_ok,t67587_ok]
  decide +kernel
def t36142 : CertTree := (.branch false t67578 [(2,t67579),(4,t67580),(5,t67581),(7,t67582)])
theorem t36142_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,7,0,2,3] [] [] t36142 = true := by
  dsimp only [t36142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67578_ok,t67579_ok,t67580_ok,t67581_ok,t67582_ok]
  decide +kernel
def t36141 : CertTree := (.branch false t67573 [(2,t67574),(4,t67575),(6,t67576),(7,t67577)])
theorem t36141_ok : checkTreeNode 11 72 8 [4,6,0,1,0,7,0,0,2,3] [] [] t36141 = true := by
  dsimp only [t36141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67573_ok,t67574_ok,t67575_ok,t67576_ok,t67577_ok]
  decide +kernel
def t36140 : CertTree := (.advance 3 5 t67572)
theorem t36140_ok : checkTreeNode 11 72 8 [4,6,0,1,7,0,0,0,2,3] [] [] t36140 = true := by
  dsimp only [t36140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67572_ok]
  decide +kernel
def t36139 : CertTree := (.dual 3 [(1,p 0xa9e79a2948)] [])
theorem t36139_ok : checkTreeNode 11 72 8 [4,6,7,1,0,0,0,0,2,3] [] [] t36139 = true := by
  decide +kernel
def t36138 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t36138_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,0,0,2,3] [7] [] t36138 = true := by
  decide +kernel
def t35524 : CertTree := (.branch false t66996 [(2,t66997),(4,t66998),(5,t66999),(6,t67000)])
theorem t35524_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,7,6,4] [] [] t35524 = true := by
  dsimp only [t35524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66996_ok,t66997_ok,t66998_ok,t66999_ok,t67000_ok]
  decide +kernel
def t35523 : CertTree := (.branch false t66991 [(2,t66992),(4,t66993),(5,t66994),(7,t66995)])
theorem t35523_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,7,0,6,4] [] [] t35523 = true := by
  dsimp only [t35523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66991_ok,t66992_ok,t66993_ok,t66994_ok,t66995_ok]
  decide +kernel
def t35522 : CertTree := (.branch false t66986 [(2,t66987),(4,t66988),(6,t66989),(7,t66990)])
theorem t35522_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,0,0,6,4] [] [] t35522 = true := by
  dsimp only [t35522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66986_ok,t66987_ok,t66988_ok,t66989_ok,t66990_ok]
  decide +kernel
def t35521 : CertTree := (.advance 3 5 t66985)
theorem t35521_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,0,0,6,4] [] [] t35521 = true := by
  dsimp only [t35521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66985_ok]
  decide +kernel
def t35520 : CertTree := (.conflictDup 1 4 8 10)
theorem t35520_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,0,0,6,4] [] [] t35520 = true := by
  decide +kernel
def t35519 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t35519_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,0,6,4] [7] [] t35519 = true := by
  decide +kernel
def t16690 : CertTree := (.advance 2 4 t36144)
theorem t16690_ok : checkTreeNode 11 72 7 [4,0,6,1,0,0,0,0,2,3] [] [] t16690 = true := by
  dsimp only [t16690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36144_ok]
  decide +kernel
def t16689 : CertTree := (.branch false t36138 [(2,t36139),(4,t36140),(5,t36141),(6,t36142),(7,t36143)])
theorem t16689_ok : checkTreeNode 11 72 7 [4,6,0,1,0,0,0,0,2,3] [] [] t16689 = true := by
  dsimp only [t16689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36138_ok,t36139_ok,t36140_ok,t36141_ok,t36142_ok,t36143_ok]
  decide +kernel
def t16688 : CertTree := (.dual 30 [(1,p 0x155554472906962882),(2,p 0x155513c62905922082),(2,p 0x153cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t16688_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,0,0,2,3] [6] [] t16688 = true := by
  decide +kernel
def t15982 : CertTree := (.branch false t35519 [(2,t35520),(4,t35521),(5,t35522),(6,t35523),(7,t35524)])
theorem t15982_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,0,6,4] [] [] t15982 = true := by
  dsimp only [t15982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35519_ok,t35520_ok,t35521_ok,t35522_ok,t35523_ok,t35524_ok]
  decide +kernel
end Pure11L72
