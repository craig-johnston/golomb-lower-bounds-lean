import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229622 : CertTree := (.conflictDup 3 5 7 10)
theorem t229622_ok : checkTreeNode 11 72 17 [5,9,1,11,13,4,3,16,6,2] [] [] t229622 = true := by
  decide +kernel
def t229621 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229621_ok : checkTreeNode 11 72 17 [5,9,1,11,13,4,3,0,6,2] [16] [] t229621 = true := by
  decide +kernel
def t228055 : CertTree := (.branch false t229621 [(7,t229622)])
theorem t228055_ok : checkTreeNode 11 72 16 [5,9,1,11,13,4,3,0,6,2] [] [] t228055 = true := by
  dsimp only [t228055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229621_ok,t229622_ok]
  decide +kernel
def t224975 : CertTree := (.conflictDup 3 5 7 10)
theorem t224975_ok : checkTreeNode 11 72 15 [5,10,1,7,13,9,3,14,4,2] [] [] t224975 = true := by
  decide +kernel
def t224974 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224974_ok : checkTreeNode 11 72 15 [5,10,1,7,13,9,3,0,4,2] [14] [] t224974 = true := by
  decide +kernel
def t224973 : CertTree := (.advance 0 3 t228055)
theorem t224973_ok : checkTreeNode 11 72 15 [5,9,1,11,13,4,3,0,6,2] [] [] t224973 = true := by
  dsimp only [t224973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228055_ok]
  decide +kernel
def t218147 : CertTree := (.conflictDup 0 3 7 9)
theorem t218147_ok : checkTreeNode 11 72 14 [5,11,1,8,0,7,3,13,4,2] [] [] t218147 = true := by
  decide +kernel
def t218146 : CertTree := (.conflictDup 1 4 4 6)
theorem t218146_ok : checkTreeNode 11 72 14 [5,11,1,8,13,7,3,0,4,2] [] [] t218146 = true := by
  decide +kernel
def t218145 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218145_ok : checkTreeNode 11 72 14 [5,11,1,8,0,7,3,0,4,2] [13] [] t218145 = true := by
  decide +kernel
def t218144 : CertTree := (.conflictDup 0 3 6 8)
theorem t218144_ok : checkTreeNode 11 72 14 [5,10,1,7,0,9,3,13,4,2] [] [] t218144 = true := by
  decide +kernel
def t218143 : CertTree := (.branch false t224974 [(7,t224975)])
theorem t218143_ok : checkTreeNode 11 72 14 [5,10,1,7,13,9,3,0,4,2] [] [] t218143 = true := by
  dsimp only [t218143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224974_ok,t224975_ok]
  decide +kernel
def t218142 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218142_ok : checkTreeNode 11 72 14 [5,10,1,7,0,9,3,0,4,2] [13] [] t218142 = true := by
  decide +kernel
def t218141 : CertTree := (.conflictDup 1 4 7 10)
theorem t218141_ok : checkTreeNode 11 72 14 [5,9,1,11,0,4,3,13,6,2] [] [] t218141 = true := by
  decide +kernel
def t218140 : CertTree := (.advance 0 2 t224973)
theorem t218140_ok : checkTreeNode 11 72 14 [5,9,1,11,13,4,3,0,6,2] [] [] t218140 = true := by
  dsimp only [t218140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224973_ok]
  decide +kernel
def t218139 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218139_ok : checkTreeNode 11 72 14 [5,9,1,11,0,4,3,0,6,2] [13] [] t218139 = true := by
  decide +kernel
def t203827 : CertTree := (.branch false t218145 [(4,t218146),(7,t218147)])
theorem t203827_ok : checkTreeNode 11 72 13 [5,11,1,8,0,7,3,0,4,2] [] [] t203827 = true := by
  dsimp only [t203827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218145_ok,t218146_ok,t218147_ok]
  decide +kernel
def t203826 : CertTree := (.conflictDup 4 6 7 10)
theorem t203826_ok : checkTreeNode 11 72 13 [5,8,1,0,11,7,3,12,4,2] [] [] t203826 = true := by
  decide +kernel
def t203825 : CertTree := (.conflictDup 1 4 4 7)
theorem t203825_ok : checkTreeNode 11 72 13 [5,8,1,12,11,7,3,0,4,2] [] [] t203825 = true := by
  decide +kernel
def t203824 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t203824_ok : checkTreeNode 11 72 13 [5,8,1,0,11,7,3,0,4,2] [12] [] t203824 = true := by
  decide +kernel
def t203823 : CertTree := (.conflictDup 2 5 7 10)
theorem t203823_ok : checkTreeNode 11 72 13 [5,8,1,10,7,0,3,12,4,2] [] [] t203823 = true := by
  decide +kernel
def t203822 : CertTree := (.conflictDup 1 4 4 6)
theorem t203822_ok : checkTreeNode 11 72 13 [5,8,1,10,7,12,3,0,4,2] [] [] t203822 = true := by
  decide +kernel
def t203821 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203821_ok : checkTreeNode 11 72 13 [5,8,1,10,7,0,3,0,4,2] [12] [] t203821 = true := by
  decide +kernel
def t203820 : CertTree := (.branch false t218142 [(4,t218143),(7,t218144)])
theorem t203820_ok : checkTreeNode 11 72 13 [5,10,1,7,0,9,3,0,4,2] [] [] t203820 = true := by
  dsimp only [t203820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218142_ok,t218143_ok,t218144_ok]
  decide +kernel
def t203819 : CertTree := (.conflictDup 3 5 7 10)
theorem t203819_ok : checkTreeNode 11 72 13 [5,9,1,7,11,0,3,12,4,2] [] [] t203819 = true := by
  decide +kernel
def t203818 : CertTree := (.conflictDup 0 3 5 7)
theorem t203818_ok : checkTreeNode 11 72 13 [5,9,1,7,11,12,3,0,4,2] [] [] t203818 = true := by
  decide +kernel
def t203817 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203817_ok : checkTreeNode 11 72 13 [5,9,1,7,11,0,3,0,4,2] [12] [] t203817 = true := by
  decide +kernel
def t203816 : CertTree := (.branch false t218139 [(4,t218140),(7,t218141)])
theorem t203816_ok : checkTreeNode 11 72 13 [5,9,1,11,0,4,3,0,6,2] [] [] t203816 = true := by
  dsimp only [t203816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218139_ok,t218140_ok,t218141_ok]
  decide +kernel
def t177954 : CertTree := (.dual 7 [(1,p 0x1e314818a3122082)] [])
theorem t177954_ok : checkTreeNode 11 72 12 [5,0,1,8,0,7,3,11,4,2] [] [] t177954 = true := by
  decide +kernel
def t177953 : CertTree := (.dual 9999 [(667,p 0x2a520e2506162082),(666,p 0x2a520e2106122082),(1334,p 0x1084)] [])
theorem t177953_ok : checkTreeNode 11 72 12 [5,0,1,8,11,7,3,0,4,2] [] [] t177953 = true := by
  decide +kernel
def t177952 : CertTree := (.advance 1 3 t203827)
theorem t177952_ok : checkTreeNode 11 72 12 [5,11,1,8,0,7,3,0,4,2] [] [] t177952 = true := by
  dsimp only [t177952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203827_ok]
  decide +kernel
def t177951 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177951_ok : checkTreeNode 11 72 12 [5,0,1,8,0,7,3,0,4,2] [11] [] t177951 = true := by
  decide +kernel
def t177950 : CertTree := (.conflictDup 0 3 6 8)
theorem t177950_ok : checkTreeNode 11 72 12 [5,8,1,0,0,7,3,11,4,2] [] [] t177950 = true := by
  decide +kernel
def t177949 : CertTree := (.branch false t203824 [(3,t203825),(7,t203826)])
theorem t177949_ok : checkTreeNode 11 72 12 [5,8,1,0,11,7,3,0,4,2] [] [] t177949 = true := by
  dsimp only [t177949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203824_ok,t203825_ok,t203826_ok]
  decide +kernel
def t177948 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t177948_ok : checkTreeNode 11 72 12 [5,8,1,11,0,7,3,0,4,2] [] [] t177948 = true := by
  decide +kernel
def t177947 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177947_ok : checkTreeNode 11 72 12 [5,8,1,0,0,7,3,0,4,2] [11] [] t177947 = true := by
  decide +kernel
def t177946 : CertTree := (.branch false t203821 [(5,t203822),(7,t203823)])
theorem t177946_ok : checkTreeNode 11 72 12 [5,8,1,10,7,0,3,0,4,2] [] [] t177946 = true := by
  dsimp only [t177946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203821_ok,t203822_ok,t203823_ok]
  decide +kernel
def t177945 : CertTree := (.advance 5 7 t203820)
theorem t177945_ok : checkTreeNode 11 72 12 [5,10,1,7,0,9,3,0,4,2] [] [] t177945 = true := by
  dsimp only [t177945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203820_ok]
  decide +kernel
def t177944 : CertTree := (.conflictDup 1 4 7 10)
theorem t177944_ok : checkTreeNode 11 72 12 [5,9,1,7,0,0,3,11,4,2] [] [] t177944 = true := by
  decide +kernel
def t177943 : CertTree := (.conflictDup 0 2 5 7)
theorem t177943_ok : checkTreeNode 11 72 12 [5,9,1,7,0,11,3,0,4,2] [] [] t177943 = true := by
  decide +kernel
def t177942 : CertTree := (.branch false t203817 [(5,t203818),(7,t203819)])
theorem t177942_ok : checkTreeNode 11 72 12 [5,9,1,7,11,0,3,0,4,2] [] [] t177942 = true := by
  dsimp only [t177942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203817_ok,t203818_ok,t203819_ok]
  decide +kernel
def t177941 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t177941_ok : checkTreeNode 11 72 12 [5,9,1,7,0,0,3,0,4,2] [11] [] t177941 = true := by
  decide +kernel
def t177940 : CertTree := (.conflictDup 0 2 6 8)
theorem t177940_ok : checkTreeNode 11 72 12 [5,9,1,0,0,4,3,11,6,2] [] [] t177940 = true := by
  decide +kernel
def t177939 : CertTree := (.conflictDup 0 3 4 6)
theorem t177939_ok : checkTreeNode 11 72 12 [5,9,1,0,11,4,3,0,6,2] [] [] t177939 = true := by
  decide +kernel
def t177938 : CertTree := (.advance 2 4 t203816)
theorem t177938_ok : checkTreeNode 11 72 12 [5,9,1,11,0,4,3,0,6,2] [] [] t177938 = true := by
  dsimp only [t177938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203816_ok]
  decide +kernel
def t177937 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177937_ok : checkTreeNode 11 72 12 [5,9,1,0,0,4,3,0,6,2] [11] [] t177937 = true := by
  decide +kernel
def t143961 : CertTree := (.conflictDup 0 3 7 10)
theorem t143961_ok : checkTreeNode 11 72 11 [7,8,1,0,5,0,3,10,4,2] [] [] t143961 = true := by
  decide +kernel
def t143960 : CertTree := (.conflictDup 0 2 4 6)
theorem t143960_ok : checkTreeNode 11 72 11 [7,8,1,0,5,10,3,0,4,2] [] [] t143960 = true := by
  decide +kernel
def t143959 : CertTree := (.conflictDup 0 2 3 5)
theorem t143959_ok : checkTreeNode 11 72 11 [7,8,1,10,5,0,3,0,4,2] [] [] t143959 = true := by
  decide +kernel
def t143958 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143958_ok : checkTreeNode 11 72 11 [7,8,1,0,5,0,3,0,4,2] [10] [] t143958 = true := by
  decide +kernel
def t143957 : CertTree := (.branch false t177951 [(1,t177952),(4,t177953),(7,t177954)])
theorem t143957_ok : checkTreeNode 11 72 11 [5,0,1,8,0,7,3,0,4,2] [] [] t143957 = true := by
  dsimp only [t143957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177951_ok,t177952_ok,t177953_ok,t177954_ok]
  decide +kernel
def t143956 : CertTree := (.branch false t177947 [(3,t177948),(4,t177949),(7,t177950)])
theorem t143956_ok : checkTreeNode 11 72 11 [5,8,1,0,0,7,3,0,4,2] [] [] t143956 = true := by
  dsimp only [t143956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177947_ok,t177948_ok,t177949_ok,t177950_ok]
  decide +kernel
def t143955 : CertTree := (.conflictDup 2 5 7 10)
theorem t143955_ok : checkTreeNode 11 72 11 [5,0,1,8,7,0,3,10,4,2] [] [] t143955 = true := by
  decide +kernel
def t143954 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143954_ok : checkTreeNode 11 72 11 [5,0,1,8,7,10,3,0,4,2] [] [] t143954 = true := by
  decide +kernel
def t143953 : CertTree := (.conflictDup 0 2 3 5)
theorem t143953_ok : checkTreeNode 11 72 11 [5,10,1,8,7,0,3,0,4,2] [] [] t143953 = true := by
  decide +kernel
def t143952 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143952_ok : checkTreeNode 11 72 11 [5,0,1,8,7,0,3,0,4,2] [10] [] t143952 = true := by
  decide +kernel
def t143951 : CertTree := (.conflictDup 0 3 7 9)
theorem t143951_ok : checkTreeNode 11 72 11 [5,8,1,0,7,0,3,10,4,2] [] [] t143951 = true := by
  decide +kernel
def t143950 : CertTree := (.conflictDup 0 2 5 7)
theorem t143950_ok : checkTreeNode 11 72 11 [5,8,1,0,7,10,3,0,4,2] [] [] t143950 = true := by
  decide +kernel
def t143949 : CertTree := (.advance 2 4 t177946)
theorem t143949_ok : checkTreeNode 11 72 11 [5,8,1,10,7,0,3,0,4,2] [] [] t143949 = true := by
  dsimp only [t143949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177946_ok]
  decide +kernel
def t143948 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143948_ok : checkTreeNode 11 72 11 [5,8,1,0,7,0,3,0,4,2] [10] [] t143948 = true := by
  decide +kernel
def t143947 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143947_ok : checkTreeNode 11 72 11 [5,0,1,7,0,9,3,10,4,2] [] [] t143947 = true := by
  decide +kernel
def t143946 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143946_ok : checkTreeNode 11 72 11 [5,0,1,7,10,9,3,0,4,2] [] [] t143946 = true := by
  decide +kernel
def t143945 : CertTree := (.advance 1 3 t177945)
theorem t143945_ok : checkTreeNode 11 72 11 [5,10,1,7,0,9,3,0,4,2] [] [] t143945 = true := by
  dsimp only [t143945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177945_ok]
  decide +kernel
def t143944 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143944_ok : checkTreeNode 11 72 11 [5,0,1,7,0,9,3,0,4,2] [10] [] t143944 = true := by
  decide +kernel
def t143943 : CertTree := (.conflictDup 3 5 7 10)
theorem t143943_ok : checkTreeNode 11 72 11 [5,0,1,7,9,0,3,10,4,2] [] [] t143943 = true := by
  decide +kernel
def t143942 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143942_ok : checkTreeNode 11 72 11 [5,0,1,7,9,10,3,0,4,2] [] [] t143942 = true := by
  decide +kernel
def t143941 : CertTree := (.conflictDup 0 3 3 5)
theorem t143941_ok : checkTreeNode 11 72 11 [5,10,1,7,9,0,3,0,4,2] [] [] t143941 = true := by
  decide +kernel
def t143940 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143940_ok : checkTreeNode 11 72 11 [5,0,1,7,9,0,3,0,4,2] [10] [] t143940 = true := by
  decide +kernel
def t143939 : CertTree := (.branch false t177941 [(4,t177942),(5,t177943),(7,t177944)])
theorem t143939_ok : checkTreeNode 11 72 11 [5,9,1,7,0,0,3,0,4,2] [] [] t143939 = true := by
  dsimp only [t143939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177941_ok,t177942_ok,t177943_ok,t177944_ok]
  decide +kernel
def t143938 : CertTree := (.conflictDup 0 3 6 8)
theorem t143938_ok : checkTreeNode 11 72 11 [5,7,1,0,9,0,3,10,4,2] [] [] t143938 = true := by
  decide +kernel
def t143937 : CertTree := (.conflictDup 0 3 5 7)
theorem t143937_ok : checkTreeNode 11 72 11 [5,7,1,0,9,10,3,0,4,2] [] [] t143937 = true := by
  decide +kernel
def t143936 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t143936_ok : checkTreeNode 11 72 11 [5,7,1,10,9,0,3,0,4,2] [] [] t143936 = true := by
  decide +kernel
def t143935 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143935_ok : checkTreeNode 11 72 11 [5,7,1,0,9,0,3,0,4,2] [10] [] t143935 = true := by
  decide +kernel
def t143934 : CertTree := (.conflictDup 4 7 7 9)
theorem t143934_ok : checkTreeNode 11 72 11 [5,0,1,0,9,4,3,10,6,2] [] [] t143934 = true := by
  decide +kernel
def t143933 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143933_ok : checkTreeNode 11 72 11 [5,0,1,10,9,4,3,0,6,2] [] [] t143933 = true := by
  decide +kernel
def t143932 : CertTree := (.conflictDup 0 3 4 7)
theorem t143932_ok : checkTreeNode 11 72 11 [5,10,1,0,9,4,3,0,6,2] [] [] t143932 = true := by
  decide +kernel
def t143931 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143931_ok : checkTreeNode 11 72 11 [5,0,1,0,9,4,3,0,6,2] [10] [] t143931 = true := by
  decide +kernel
def t143930 : CertTree := (.branch false t177937 [(3,t177938),(4,t177939),(7,t177940)])
theorem t143930_ok : checkTreeNode 11 72 11 [5,9,1,0,0,4,3,0,6,2] [] [] t143930 = true := by
  dsimp only [t143930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177937_ok,t177938_ok,t177939_ok,t177940_ok]
  decide +kernel
def t143929 : CertTree := (.conflictDup 0 3 7 9)
theorem t143929_ok : checkTreeNode 11 72 11 [6,8,1,0,4,0,3,10,5,2] [] [] t143929 = true := by
  decide +kernel
def t143928 : CertTree := (.conflictDup 0 2 4 6)
theorem t143928_ok : checkTreeNode 11 72 11 [6,8,1,0,4,10,3,0,5,2] [] [] t143928 = true := by
  decide +kernel
def t143927 : CertTree := (.conflictDup 0 2 3 5)
theorem t143927_ok : checkTreeNode 11 72 11 [6,8,1,10,4,0,3,0,5,2] [] [] t143927 = true := by
  decide +kernel
def t143926 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143926_ok : checkTreeNode 11 72 11 [6,8,1,0,4,0,3,0,5,2] [10] [] t143926 = true := by
  decide +kernel
def t104565 : CertTree := (.branch false t143958 [(3,t143959),(5,t143960),(7,t143961)])
theorem t104565_ok : checkTreeNode 11 72 10 [7,8,1,0,5,0,3,0,4,2] [] [] t104565 = true := by
  dsimp only [t104565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143958_ok,t143959_ok,t143960_ok,t143961_ok]
  decide +kernel
def t104564 : CertTree := (.conflictDup 4 6 7 10)
theorem t104564_ok : checkTreeNode 11 72 10 [5,0,1,0,8,7,3,9,4,2] [] [] t104564 = true := by
  decide +kernel
def t104563 : CertTree := (.conflictDup 2 4 5 7)
theorem t104563_ok : checkTreeNode 11 72 10 [5,0,1,9,8,7,3,0,4,2] [] [] t104563 = true := by
  decide +kernel
def t104562 : CertTree := (.conflictDup 1 3 5 7)
theorem t104562_ok : checkTreeNode 11 72 10 [5,9,1,0,8,7,3,0,4,2] [] [] t104562 = true := by
  decide +kernel
def t104561 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104561_ok : checkTreeNode 11 72 10 [5,0,1,0,8,7,3,0,4,2] [9] [] t104561 = true := by
  decide +kernel
def t104560 : CertTree := (.advance 5 7 t143957)
theorem t104560_ok : checkTreeNode 11 72 10 [5,0,1,8,0,7,3,0,4,2] [] [] t104560 = true := by
  dsimp only [t104560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143957_ok]
  decide +kernel
def t104559 : CertTree := (.advance 5 7 t143956)
theorem t104559_ok : checkTreeNode 11 72 10 [5,8,1,0,0,7,3,0,4,2] [] [] t104559 = true := by
  dsimp only [t104559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143956_ok]
  decide +kernel
def t104558 : CertTree := (.conflictDup 4 6 7 10)
theorem t104558_ok : checkTreeNode 11 72 10 [5,0,1,0,7,8,3,9,4,2] [] [] t104558 = true := by
  decide +kernel
def t104557 : CertTree := (.dual 25 [(1,p 0x2a520e2106162082),(2,p 0x2a520e2106122082),(1,p 0x152107122082)] [])
theorem t104557_ok : checkTreeNode 11 72 10 [5,0,1,9,7,8,3,0,4,2] [] [] t104557 = true := by
  decide +kernel
def t104556 : CertTree := (.conflictDup 0 3 4 6)
theorem t104556_ok : checkTreeNode 11 72 10 [5,9,1,0,7,8,3,0,4,2] [] [] t104556 = true := by
  decide +kernel
def t104555 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104555_ok : checkTreeNode 11 72 10 [5,0,1,0,7,8,3,0,4,2] [9] [] t104555 = true := by
  decide +kernel
def t104554 : CertTree := (.branch false t143952 [(1,t143953),(5,t143954),(7,t143955)])
theorem t104554_ok : checkTreeNode 11 72 10 [5,0,1,8,7,0,3,0,4,2] [] [] t104554 = true := by
  dsimp only [t104554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143952_ok,t143953_ok,t143954_ok,t143955_ok]
  decide +kernel
def t104553 : CertTree := (.branch false t143948 [(3,t143949),(5,t143950),(7,t143951)])
theorem t104553_ok : checkTreeNode 11 72 10 [5,8,1,0,7,0,3,0,4,2] [] [] t104553 = true := by
  dsimp only [t104553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143948_ok,t143949_ok,t143950_ok,t143951_ok]
  decide +kernel
def t104552 : CertTree := (.dual 10002 [(1000,p 0x99e314818a3122082),(667,p 0x79a294814a3122082)] [])
theorem t104552_ok : checkTreeNode 11 72 10 [5,0,1,7,0,0,3,9,4,2] [] [] t104552 = true := by
  decide +kernel
def t104551 : CertTree := (.branch false t143944 [(1,t143945),(4,t143946),(7,t143947)])
theorem t104551_ok : checkTreeNode 11 72 10 [5,0,1,7,0,9,3,0,4,2] [] [] t104551 = true := by
  dsimp only [t104551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143944_ok,t143945_ok,t143946_ok,t143947_ok]
  decide +kernel
def t104550 : CertTree := (.branch false t143940 [(1,t143941),(5,t143942),(7,t143943)])
theorem t104550_ok : checkTreeNode 11 72 10 [5,0,1,7,9,0,3,0,4,2] [] [] t104550 = true := by
  dsimp only [t104550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143940_ok,t143941_ok,t143942_ok,t143943_ok]
  decide +kernel
def t104549 : CertTree := (.advance 1 3 t143939)
theorem t104549_ok : checkTreeNode 11 72 10 [5,9,1,7,0,0,3,0,4,2] [] [] t104549 = true := by
  dsimp only [t104549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143939_ok]
  decide +kernel
def t104548 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104548_ok : checkTreeNode 11 72 10 [5,0,1,7,0,0,3,0,4,2] [9] [] t104548 = true := by
  decide +kernel
def t104547 : CertTree := (.conflictDup 0 3 7 9)
theorem t104547_ok : checkTreeNode 11 72 10 [5,7,1,0,0,0,3,9,4,2] [] [] t104547 = true := by
  decide +kernel
def t104546 : CertTree := (.conflictDup 0 2 5 7)
theorem t104546_ok : checkTreeNode 11 72 10 [5,7,1,0,0,9,3,0,4,2] [] [] t104546 = true := by
  decide +kernel
def t104545 : CertTree := (.branch false t143935 [(3,t143936),(5,t143937),(7,t143938)])
theorem t104545_ok : checkTreeNode 11 72 10 [5,7,1,0,9,0,3,0,4,2] [] [] t104545 = true := by
  dsimp only [t104545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143935_ok,t143936_ok,t143937_ok,t143938_ok]
  decide +kernel
def t104544 : CertTree := (.dual 10000 [(1111,p 0xa94838f3452902946),(1111,p 0x1321071e294a),(4445,p 0x1a294a)] [])
theorem t104544_ok : checkTreeNode 11 72 10 [5,7,1,9,0,0,3,0,4,2] [] [] t104544 = true := by
  decide +kernel
def t104543 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t104543_ok : checkTreeNode 11 72 10 [5,7,1,0,0,0,3,0,4,2] [9] [] t104543 = true := by
  decide +kernel
def t104542 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t104542_ok : checkTreeNode 11 72 10 [5,0,1,0,0,4,3,9,6,2] [] [] t104542 = true := by
  decide +kernel
def t104541 : CertTree := (.branch false t143931 [(1,t143932),(3,t143933),(7,t143934)])
theorem t104541_ok : checkTreeNode 11 72 10 [5,0,1,0,9,4,3,0,6,2] [] [] t104541 = true := by
  dsimp only [t104541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143931_ok,t143932_ok,t143933_ok,t143934_ok]
  decide +kernel
def t104540 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0x1884)] [])
theorem t104540_ok : checkTreeNode 11 72 10 [5,0,1,9,0,4,3,0,6,2] [] [] t104540 = true := by
  decide +kernel
def t104539 : CertTree := (.advance 1 3 t143930)
theorem t104539_ok : checkTreeNode 11 72 10 [5,9,1,0,0,4,3,0,6,2] [] [] t104539 = true := by
  dsimp only [t104539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143930_ok]
  decide +kernel
def t104538 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t104538_ok : checkTreeNode 11 72 10 [5,0,1,0,0,4,3,0,6,2] [9] [] t104538 = true := by
  decide +kernel
def t104537 : CertTree := (.conflictDup 4 6 6 8)
theorem t104537_ok : checkTreeNode 11 72 10 [6,0,1,0,4,8,3,9,5,2] [] [] t104537 = true := by
  decide +kernel
def t104536 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104536_ok : checkTreeNode 11 72 10 [6,0,1,9,4,8,3,0,5,2] [] [] t104536 = true := by
  decide +kernel
def t104535 : CertTree := (.conflictDup 0 2 4 7)
theorem t104535_ok : checkTreeNode 11 72 10 [6,9,1,0,4,8,3,0,5,2] [] [] t104535 = true := by
  decide +kernel
def t104534 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104534_ok : checkTreeNode 11 72 10 [6,0,1,0,4,8,3,0,5,2] [9] [] t104534 = true := by
  decide +kernel
def t104533 : CertTree := (.branch false t143926 [(3,t143927),(5,t143928),(7,t143929)])
theorem t104533_ok : checkTreeNode 11 72 10 [6,8,1,0,4,0,3,0,5,2] [] [] t104533 = true := by
  dsimp only [t104533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143926_ok,t143927_ok,t143928_ok,t143929_ok]
  decide +kernel
def t104532 : CertTree := (.conflictDup 0 2 6 8)
theorem t104532_ok : checkTreeNode 11 72 10 [7,5,1,0,4,0,3,9,8,2] [] [] t104532 = true := by
  decide +kernel
def t104531 : CertTree := (.conflictDup 0 2 5 7)
theorem t104531_ok : checkTreeNode 11 72 10 [7,5,1,0,4,9,3,0,8,2] [] [] t104531 = true := by
  decide +kernel
def t104530 : CertTree := (.conflictDup 2 4 8 10)
theorem t104530_ok : checkTreeNode 11 72 10 [7,5,1,9,4,0,3,0,8,2] [] [] t104530 = true := by
  decide +kernel
def t104529 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t104529_ok : checkTreeNode 11 72 10 [7,5,1,0,4,0,3,0,8,2] [9] [] t104529 = true := by
  decide +kernel
def t104528 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104528_ok : checkTreeNode 11 72 10 [5,0,1,0,4,7,3,9,6,2] [] [] t104528 = true := by
  decide +kernel
def t104527 : CertTree := (.conflictDup 2 4 5 7)
theorem t104527_ok : checkTreeNode 11 72 10 [5,0,1,9,4,7,3,0,6,2] [] [] t104527 = true := by
  decide +kernel
def t104526 : CertTree := (.conflictDup 1 3 5 7)
theorem t104526_ok : checkTreeNode 11 72 10 [5,9,1,0,4,7,3,0,6,2] [] [] t104526 = true := by
  decide +kernel
def t104525 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104525_ok : checkTreeNode 11 72 10 [5,0,1,0,4,7,3,0,6,2] [9] [] t104525 = true := by
  decide +kernel
def t104524 : CertTree := (.conflictDup 0 3 6 8)
theorem t104524_ok : checkTreeNode 11 72 10 [5,6,1,0,4,0,3,9,8,2] [] [] t104524 = true := by
  decide +kernel
def t104523 : CertTree := (.conflictDup 0 3 5 7)
theorem t104523_ok : checkTreeNode 11 72 10 [5,6,1,0,4,9,3,0,8,2] [] [] t104523 = true := by
  decide +kernel
def t104522 : CertTree := (.conflictDup 2 4 8 10)
theorem t104522_ok : checkTreeNode 11 72 10 [5,6,1,9,4,0,3,0,8,2] [] [] t104522 = true := by
  decide +kernel
def t104521 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t104521_ok : checkTreeNode 11 72 10 [5,6,1,0,4,0,3,0,8,2] [9] [] t104521 = true := by
  decide +kernel
def t65680 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65680_ok : checkTreeNode 11 72 9 [7,0,1,0,5,0,3,8,4,2] [] [] t65680 = true := by
  decide +kernel
def t65679 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f1c831a2882),(333,p 0xa94838b14830e1882)] [])
theorem t65679_ok : checkTreeNode 11 72 9 [7,0,1,0,5,8,3,0,4,2] [] [] t65679 = true := by
  decide +kernel
def t65678 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65678_ok : checkTreeNode 11 72 9 [7,0,1,8,5,0,3,0,4,2] [] [] t65678 = true := by
  decide +kernel
def t65677 : CertTree := (.advance 1 3 t104565)
theorem t65677_ok : checkTreeNode 11 72 9 [7,8,1,0,5,0,3,0,4,2] [] [] t65677 = true := by
  dsimp only [t65677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104565_ok]
  decide +kernel
def t65676 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65676_ok : checkTreeNode 11 72 9 [7,0,1,0,5,0,3,0,4,2] [8] [] t65676 = true := by
  decide +kernel
def t65675 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t65675_ok : checkTreeNode 11 72 9 [5,0,1,0,0,7,3,8,4,2] [] [] t65675 = true := by
  decide +kernel
def t65674 : CertTree := (.branch false t104561 [(1,t104562),(3,t104563),(7,t104564)])
theorem t65674_ok : checkTreeNode 11 72 9 [5,0,1,0,8,7,3,0,4,2] [] [] t65674 = true := by
  dsimp only [t65674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104561_ok,t104562_ok,t104563_ok,t104564_ok]
  decide +kernel
def t65673 : CertTree := (.advance 2 4 t104560)
theorem t65673_ok : checkTreeNode 11 72 9 [5,0,1,8,0,7,3,0,4,2] [] [] t65673 = true := by
  dsimp only [t65673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104560_ok]
  decide +kernel
def t65672 : CertTree := (.advance 1 3 t104559)
theorem t65672_ok : checkTreeNode 11 72 9 [5,8,1,0,0,7,3,0,4,2] [] [] t65672 = true := by
  dsimp only [t65672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104559_ok]
  decide +kernel
def t65671 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65671_ok : checkTreeNode 11 72 9 [5,0,1,0,0,7,3,0,4,2] [8] [] t65671 = true := by
  decide +kernel
def t65670 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65670_ok : checkTreeNode 11 72 9 [5,0,1,0,7,0,3,8,4,2] [] [] t65670 = true := by
  decide +kernel
def t65669 : CertTree := (.branch false t104555 [(1,t104556),(3,t104557),(7,t104558)])
theorem t65669_ok : checkTreeNode 11 72 9 [5,0,1,0,7,8,3,0,4,2] [] [] t65669 = true := by
  dsimp only [t65669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104555_ok,t104556_ok,t104557_ok,t104558_ok]
  decide +kernel
def t65668 : CertTree := (.advance 2 4 t104554)
theorem t65668_ok : checkTreeNode 11 72 9 [5,0,1,8,7,0,3,0,4,2] [] [] t65668 = true := by
  dsimp only [t65668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104554_ok]
  decide +kernel
def t65667 : CertTree := (.advance 1 3 t104553)
theorem t65667_ok : checkTreeNode 11 72 9 [5,8,1,0,7,0,3,0,4,2] [] [] t65667 = true := by
  dsimp only [t65667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104553_ok]
  decide +kernel
def t65666 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65666_ok : checkTreeNode 11 72 9 [5,0,1,0,7,0,3,0,4,2] [8] [] t65666 = true := by
  decide +kernel
def t65665 : CertTree := (.branch false t104548 [(1,t104549),(4,t104550),(5,t104551),(7,t104552)])
theorem t65665_ok : checkTreeNode 11 72 9 [5,0,1,7,0,0,3,0,4,2] [] [] t65665 = true := by
  dsimp only [t65665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104548_ok,t104549_ok,t104550_ok,t104551_ok,t104552_ok]
  decide +kernel
def t65664 : CertTree := (.branch false t104543 [(3,t104544),(4,t104545),(5,t104546),(7,t104547)])
theorem t65664_ok : checkTreeNode 11 72 9 [5,7,1,0,0,0,3,0,4,2] [] [] t65664 = true := by
  dsimp only [t65664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104543_ok,t104544_ok,t104545_ok,t104546_ok,t104547_ok]
  decide +kernel
def t65663 : CertTree := (.branch false t104538 [(1,t104539),(3,t104540),(4,t104541),(7,t104542)])
theorem t65663_ok : checkTreeNode 11 72 9 [5,0,1,0,0,4,3,0,6,2] [] [] t65663 = true := by
  dsimp only [t65663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104538_ok,t104539_ok,t104540_ok,t104541_ok,t104542_ok]
  decide +kernel
def t65662 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65662_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,3,8,5,2] [] [] t65662 = true := by
  decide +kernel
def t65661 : CertTree := (.branch false t104534 [(1,t104535),(3,t104536),(7,t104537)])
theorem t65661_ok : checkTreeNode 11 72 9 [6,0,1,0,4,8,3,0,5,2] [] [] t65661 = true := by
  dsimp only [t65661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104534_ok,t104535_ok,t104536_ok,t104537_ok]
  decide +kernel
def t65660 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65660_ok : checkTreeNode 11 72 9 [6,0,1,8,4,0,3,0,5,2] [] [] t65660 = true := by
  decide +kernel
def t65659 : CertTree := (.advance 1 3 t104533)
theorem t65659_ok : checkTreeNode 11 72 9 [6,8,1,0,4,0,3,0,5,2] [] [] t65659 = true := by
  dsimp only [t65659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104533_ok]
  decide +kernel
def t65658 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65658_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,3,0,5,2] [8] [] t65658 = true := by
  decide +kernel
def t65657 : CertTree := (.branch false t104529 [(3,t104530),(5,t104531),(7,t104532)])
theorem t65657_ok : checkTreeNode 11 72 9 [7,5,1,0,4,0,3,0,8,2] [] [] t65657 = true := by
  dsimp only [t65657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104529_ok,t104530_ok,t104531_ok,t104532_ok]
  decide +kernel
def t65656 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(1428,p 0x94a4318c)] [])
theorem t65656_ok : checkTreeNode 11 72 9 [7,5,1,0,4,0,3,8,0,2] [] [] t65656 = true := by
  decide +kernel
def t65655 : CertTree := (.conflictDup 0 2 4 6)
theorem t65655_ok : checkTreeNode 11 72 9 [7,5,1,0,4,8,3,0,0,2] [] [] t65655 = true := by
  decide +kernel
def t65654 : CertTree := (.conflictDup 0 2 3 5)
theorem t65654_ok : checkTreeNode 11 72 9 [7,5,1,8,4,0,3,0,0,2] [] [] t65654 = true := by
  decide +kernel
def t65653 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65653_ok : checkTreeNode 11 72 9 [7,5,1,0,4,0,3,0,0,2] [8] [] t65653 = true := by
  decide +kernel
def t65652 : CertTree := (.branch false t104525 [(1,t104526),(3,t104527),(7,t104528)])
theorem t65652_ok : checkTreeNode 11 72 9 [5,0,1,0,4,7,3,0,6,2] [] [] t65652 = true := by
  dsimp only [t65652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104525_ok,t104526_ok,t104527_ok,t104528_ok]
  decide +kernel
def t65651 : CertTree := (.branch false t104521 [(3,t104522),(5,t104523),(7,t104524)])
theorem t65651_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,3,0,8,2] [] [] t65651 = true := by
  dsimp only [t65651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104521_ok,t104522_ok,t104523_ok,t104524_ok]
  decide +kernel
def t65650 : CertTree := (.conflictDup 0 2 6 8)
theorem t65650_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,3,8,0,2] [] [] t65650 = true := by
  decide +kernel
def t65649 : CertTree := (.conflictDup 0 2 5 7)
theorem t65649_ok : checkTreeNode 11 72 9 [5,6,1,0,4,8,3,0,0,2] [] [] t65649 = true := by
  decide +kernel
def t65648 : CertTree := (.conflictDup 0 3 3 5)
theorem t65648_ok : checkTreeNode 11 72 9 [5,6,1,8,4,0,3,0,0,2] [] [] t65648 = true := by
  decide +kernel
def t65647 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65647_ok : checkTreeNode 11 72 9 [5,6,1,0,4,0,3,0,0,2] [8] [] t65647 = true := by
  decide +kernel
def t34683 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34683_ok : checkTreeNode 11 72 8 [0,0,1,0,5,0,3,7,4,2] [] [] t34683 = true := by
  decide +kernel
def t34682 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34682_ok : checkTreeNode 11 72 8 [0,0,1,0,5,7,3,0,4,2] [] [] t34682 = true := by
  decide +kernel
def t34681 : CertTree := (.dual 9999 [(667,p 0x2a520e4c731439882c9),(666,p 0x2a520e4473143988249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t34681_ok : checkTreeNode 11 72 8 [0,0,1,7,5,0,3,0,4,2] [] [] t34681 = true := by
  decide +kernel
def t34680 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34680_ok : checkTreeNode 11 72 8 [0,7,1,0,5,0,3,0,4,2] [] [] t34680 = true := by
  decide +kernel
def t34679 : CertTree := (.branch false t65676 [(1,t65677),(3,t65678),(5,t65679),(7,t65680)])
theorem t34679_ok : checkTreeNode 11 72 8 [7,0,1,0,5,0,3,0,4,2] [] [] t34679 = true := by
  dsimp only [t34679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65676_ok,t65677_ok,t65678_ok,t65679_ok,t65680_ok]
  decide +kernel
def t34678 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34678_ok : checkTreeNode 11 72 8 [0,0,1,0,5,0,3,0,4,2] [7] [] t34678 = true := by
  decide +kernel
def t34677 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t34677_ok : checkTreeNode 11 72 8 [5,0,1,0,0,0,3,7,4,2] [] [] t34677 = true := by
  decide +kernel
def t34676 : CertTree := (.branch false t65671 [(1,t65672),(3,t65673),(4,t65674),(7,t65675)])
theorem t34676_ok : checkTreeNode 11 72 8 [5,0,1,0,0,7,3,0,4,2] [] [] t34676 = true := by
  dsimp only [t34676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65671_ok,t65672_ok,t65673_ok,t65674_ok,t65675_ok]
  decide +kernel
def t34675 : CertTree := (.branch false t65666 [(1,t65667),(3,t65668),(5,t65669),(7,t65670)])
theorem t34675_ok : checkTreeNode 11 72 8 [5,0,1,0,7,0,3,0,4,2] [] [] t34675 = true := by
  dsimp only [t34675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65666_ok,t65667_ok,t65668_ok,t65669_ok,t65670_ok]
  decide +kernel
def t34674 : CertTree := (.advance 2 4 t65665)
theorem t34674_ok : checkTreeNode 11 72 8 [5,0,1,7,0,0,3,0,4,2] [] [] t34674 = true := by
  dsimp only [t34674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65665_ok]
  decide +kernel
def t34673 : CertTree := (.advance 1 3 t65664)
theorem t34673_ok : checkTreeNode 11 72 8 [5,7,1,0,0,0,3,0,4,2] [] [] t34673 = true := by
  dsimp only [t34673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65664_ok]
  decide +kernel
def t34672 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34672_ok : checkTreeNode 11 72 8 [5,0,1,0,0,0,3,0,4,2] [7] [] t34672 = true := by
  decide +kernel
def t34671 : CertTree := (.advance 8 10 t65663)
theorem t34671_ok : checkTreeNode 11 72 8 [5,0,1,0,0,4,3,0,6,2] [] [] t34671 = true := by
  dsimp only [t34671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65663_ok]
  decide +kernel
def t34670 : CertTree := (.branch false t65658 [(1,t65659),(3,t65660),(5,t65661),(7,t65662)])
theorem t34670_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,3,0,5,2] [] [] t34670 = true := by
  dsimp only [t34670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65658_ok,t65659_ok,t65660_ok,t65661_ok,t65662_ok]
  decide +kernel
def t34669 : CertTree := (.dual 10005 [(385,p 0x54a41ca94628f1c830e410b),(769,p 0x54a41c88e628b14830a4107)] [])
theorem t34669_ok : checkTreeNode 11 72 8 [0,5,1,0,4,0,3,0,7,2] [] [] t34669 = true := by
  decide +kernel
def t34668 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628d1483084109),(834,p 0xa94940a49c88e628b1483084107)] [])
theorem t34668_ok : checkTreeNode 11 72 8 [0,5,1,0,4,0,3,7,0,2] [] [] t34668 = true := by
  decide +kernel
def t34667 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t34667_ok : checkTreeNode 11 72 8 [0,5,1,0,4,7,3,0,0,2] [] [] t34667 = true := by
  decide +kernel
def t34666 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t34666_ok : checkTreeNode 11 72 8 [0,5,1,7,4,0,3,0,0,2] [] [] t34666 = true := by
  decide +kernel
def t34665 : CertTree := (.branch false t65653 [(3,t65654),(5,t65655),(7,t65656),(8,t65657)])
theorem t34665_ok : checkTreeNode 11 72 8 [7,5,1,0,4,0,3,0,0,2] [] [] t34665 = true := by
  dsimp only [t34665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65653_ok,t65654_ok,t65655_ok,t65656_ok,t65657_ok]
  decide +kernel
def t34664 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t34664_ok : checkTreeNode 11 72 8 [0,5,1,0,4,0,3,0,0,2] [7] [] t34664 = true := by
  decide +kernel
def t34663 : CertTree := (.dual 11 [(1,p 0x88e628d1483122082),(1,p 0x88e628b14830e1882)] [])
theorem t34663_ok : checkTreeNode 11 72 8 [5,0,1,0,4,0,3,7,6,2] [] [] t34663 = true := by
  decide +kernel
def t34662 : CertTree := (.advance 8 10 t65652)
theorem t34662_ok : checkTreeNode 11 72 8 [5,0,1,0,4,7,3,0,6,2] [] [] t34662 = true := by
  dsimp only [t34662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65652_ok]
  decide +kernel
def t34661 : CertTree := (.conflictDup 2 4 8 10)
theorem t34661_ok : checkTreeNode 11 72 8 [5,0,1,7,4,0,3,0,6,2] [] [] t34661 = true := by
  decide +kernel
def t34660 : CertTree := (.conflictDup 1 3 8 10)
theorem t34660_ok : checkTreeNode 11 72 8 [5,7,1,0,4,0,3,0,6,2] [] [] t34660 = true := by
  decide +kernel
def t34659 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34659_ok : checkTreeNode 11 72 8 [5,0,1,0,4,0,3,0,6,2] [7] [] t34659 = true := by
  decide +kernel
def t34658 : CertTree := (.branch false t65647 [(3,t65648),(5,t65649),(7,t65650),(8,t65651)])
theorem t34658_ok : checkTreeNode 11 72 8 [5,6,1,0,4,0,3,0,0,2] [] [] t34658 = true := by
  dsimp only [t34658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65647_ok,t65648_ok,t65649_ok,t65650_ok,t65651_ok]
  decide +kernel
def t15434 : CertTree := (.branch false t34678 [(0,t34679),(1,t34680),(3,t34681),(5,t34682),(7,t34683)])
theorem t15434_ok : checkTreeNode 11 72 7 [0,0,1,0,5,0,3,0,4,2] [] [] t15434 = true := by
  dsimp only [t15434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34678_ok,t34679_ok,t34680_ok,t34681_ok,t34682_ok,t34683_ok]
  decide +kernel
def t15433 : CertTree := (.branch false t34672 [(1,t34673),(3,t34674),(4,t34675),(5,t34676),(7,t34677)])
theorem t15433_ok : checkTreeNode 11 72 7 [5,0,1,0,0,0,3,0,4,2] [] [] t15433 = true := by
  dsimp only [t15433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34672_ok,t34673_ok,t34674_ok,t34675_ok,t34676_ok,t34677_ok]
  decide +kernel
def t15432 : CertTree := (.advance 5 7 t34671)
theorem t15432_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,3,0,6,2] [] [] t15432 = true := by
  dsimp only [t15432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34671_ok]
  decide +kernel
def t15431 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44d1883122082)] [])
theorem t15431_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,3,6,0,2] [] [] t15431 = true := by
  decide +kernel
def t15430 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t15430_ok : checkTreeNode 11 72 7 [5,0,1,0,6,4,3,0,0,2] [] [] t15430 = true := by
  decide +kernel
def t15429 : CertTree := (.conflictDup 2 4 5 7)
theorem t15429_ok : checkTreeNode 11 72 7 [5,0,1,6,0,4,3,0,0,2] [] [] t15429 = true := by
  decide +kernel
def t15428 : CertTree := (.conflictDup 1 3 5 7)
theorem t15428_ok : checkTreeNode 11 72 7 [5,6,1,0,0,4,3,0,0,2] [] [] t15428 = true := by
  decide +kernel
def t15427 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t15427_ok : checkTreeNode 11 72 7 [5,0,1,0,0,4,3,0,0,2] [6] [] t15427 = true := by
  decide +kernel
def t15426 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t15426_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,3,6,5,2] [] [] t15426 = true := by
  decide +kernel
def t15425 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t15425_ok : checkTreeNode 11 72 7 [0,0,1,0,4,6,3,0,5,2] [] [] t15425 = true := by
  decide +kernel
def t15424 : CertTree := (.conflictDup 2 4 8 10)
theorem t15424_ok : checkTreeNode 11 72 7 [0,0,1,6,4,0,3,0,5,2] [] [] t15424 = true := by
  decide +kernel
def t15423 : CertTree := (.conflictDup 1 3 8 10)
theorem t15423_ok : checkTreeNode 11 72 7 [0,6,1,0,4,0,3,0,5,2] [] [] t15423 = true := by
  decide +kernel
def t15422 : CertTree := (.advance 8 10 t34670)
theorem t15422_ok : checkTreeNode 11 72 7 [6,0,1,0,4,0,3,0,5,2] [] [] t15422 = true := by
  dsimp only [t15422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34670_ok]
  decide +kernel
def t15421 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t15421_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,3,0,5,2] [6] [] t15421 = true := by
  decide +kernel
def t15420 : CertTree := (.branch false t34664 [(0,t34665),(3,t34666),(5,t34667),(7,t34668),(8,t34669)])
theorem t15420_ok : checkTreeNode 11 72 7 [0,5,1,0,4,0,3,0,0,2] [] [] t15420 = true := by
  dsimp only [t15420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34664_ok,t34665_ok,t34666_ok,t34667_ok,t34668_ok,t34669_ok]
  decide +kernel
def t15419 : CertTree := (.branch false t34659 [(1,t34660),(3,t34661),(5,t34662),(7,t34663)])
theorem t15419_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,3,0,6,2] [] [] t15419 = true := by
  dsimp only [t15419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34659_ok,t34660_ok,t34661_ok,t34662_ok,t34663_ok]
  decide +kernel
def t15418 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t15418_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,3,6,0,2] [] [] t15418 = true := by
  decide +kernel
def t15417 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t15417_ok : checkTreeNode 11 72 7 [5,0,1,0,4,6,3,0,0,2] [] [] t15417 = true := by
  decide +kernel
def t15416 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(1,p 0xaa2420e)] [])
theorem t15416_ok : checkTreeNode 11 72 7 [5,0,1,6,4,0,3,0,0,2] [] [] t15416 = true := by
  decide +kernel
def t15415 : CertTree := (.advance 1 3 t34658)
theorem t15415_ok : checkTreeNode 11 72 7 [5,6,1,0,4,0,3,0,0,2] [] [] t15415 = true := by
  dsimp only [t15415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34658_ok]
  decide +kernel
def t15414 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t15414_ok : checkTreeNode 11 72 7 [5,0,1,0,4,0,3,0,0,2] [6] [] t15414 = true := by
  decide +kernel
def t5280 : CertTree := (.dual 30 [(1,p 0x2a89e31062cb),(2,p 0x2279a2906249),(2,p 0x79a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t5280_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,3,5,4,2] [] [] t5280 = true := by
  decide +kernel
def t5279 : CertTree := (.dual 10001 [(500,p 0xa94838a41899e39062c9),(167,p 0xa94838a41879e39062c9),(333,p 0xa94838a41879a3106249),(1667,p 0x1c3),(4333,p 0x3)] [])
theorem t5279_ok : checkTreeNode 11 72 6 [0,0,1,0,0,5,3,0,4,2] [] [] t5279 = true := by
  decide +kernel
def t5278 : CertTree := (.advance 8 10 t15434)
theorem t5278_ok : checkTreeNode 11 72 6 [0,0,1,0,5,0,3,0,4,2] [] [] t5278 = true := by
  dsimp only [t5278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15434_ok]
  decide +kernel
def t5277 : CertTree := (.conflictDup 2 4 8 10)
theorem t5277_ok : checkTreeNode 11 72 6 [0,0,1,5,0,0,3,0,4,2] [] [] t5277 = true := by
  decide +kernel
def t5276 : CertTree := (.conflictDup 1 3 8 10)
theorem t5276_ok : checkTreeNode 11 72 6 [0,5,1,0,0,0,3,0,4,2] [] [] t5276 = true := by
  decide +kernel
def t5275 : CertTree := (.advance 8 10 t15433)
theorem t5275_ok : checkTreeNode 11 72 6 [5,0,1,0,0,0,3,0,4,2] [] [] t5275 = true := by
  dsimp only [t5275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15433_ok]
  decide +kernel
def t5274 : CertTree := (.dual 30 [(1,p 0x1529072a89e31062cb),(2,p 0x1529072279a2906249),(2,p 0xa42079a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t5274_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,3,0,4,2] [5] [] t5274 = true := by
  decide +kernel
def t5273 : CertTree := (.conflictDup 5 7 8 10)
theorem t5273_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,3,0,5,2] [] [] t5273 = true := by
  decide +kernel
def t5272 : CertTree := (.dual 10001 [(435,p 0x15292814938a49889e31062cb),(326,p 0x15292814938a49889a2906249),(326,p 0xa94940a49c79a2906249),(326,p 0xa94940a49c79221061c7)] [])
theorem t5272_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,3,5,0,2] [] [] t5272 = true := by
  decide +kernel
def t5271 : CertTree := (.dual 10000 [(714,p 0x1554a41c520c29051e390634d),(715,p 0x2a4a101c7),(3571,p 0x3)] [])
theorem t5271_ok : checkTreeNode 11 72 6 [0,0,1,0,5,4,3,0,0,2] [] [] t5271 = true := by
  decide +kernel
def t5270 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729039463cf),(952,p 0x1554a41c520c3c72903146249),(1111,p 0x4a52145),(2857,p 0x3)] [])
theorem t5270_ok : checkTreeNode 11 72 6 [0,0,1,5,0,4,3,0,0,2] [] [] t5270 = true := by
  decide +kernel
def t5269 : CertTree := (.dual 10001 [(141,p 0x1554a41c520c44f1c830e410b),(915,p 0x1554841c420c3c91083084107),(1338,p 0x1544841c420c3c91083084107),(1268,p 0xa4a45884205)] [])
theorem t5269_ok : checkTreeNode 11 72 6 [0,5,1,0,0,4,3,0,0,2] [] [] t5269 = true := by
  decide +kernel
def t5268 : CertTree := (.branch false t15427 [(1,t15428),(3,t15429),(4,t15430),(7,t15431),(8,t15432)])
theorem t5268_ok : checkTreeNode 11 72 6 [5,0,1,0,0,4,3,0,0,2] [] [] t5268 = true := by
  dsimp only [t5268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15427_ok,t15428_ok,t15429_ok,t15430_ok,t15431_ok,t15432_ok]
  decide +kernel
def t5267 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e31062cb),(2,p 0x2aa94838841879a2906249),(2,p 0x1529081a29081c7),(1,p 0x2929162108145),(9,p 0x3)] [])
theorem t5267_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,3,0,0,2] [5] [] t5267 = true := by
  decide +kernel
def t5266 : CertTree := (.branch false t15421 [(0,t15422),(1,t15423),(3,t15424),(5,t15425),(7,t15426)])
theorem t5266_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,3,0,5,2] [] [] t5266 = true := by
  dsimp only [t5266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15421_ok,t15422_ok,t15423_ok,t15424_ok,t15425_ok,t15426_ok]
  decide +kernel
def t5265 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t5265_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,3,5,0,2] [] [] t5265 = true := by
  decide +kernel
def t5264 : CertTree := (.dual 10000 [(714,p 0x1554a41c520c29051e390634d),(715,p 0x2a4a101c7),(3571,p 0x3)] [])
theorem t5264_ok : checkTreeNode 11 72 6 [0,0,1,0,4,5,3,0,0,2] [] [] t5264 = true := by
  decide +kernel
def t5263 : CertTree := (.dual 9999 [(833,p 0x1554a41c98e628631031862c9),(417,p 0x1554941c88c62863103186249),(208,p 0x55521071e318a249),(209,p 0xa4a4318c1c3),(416,p 0x149483),(3542,p 0x3)] [])
theorem t5263_ok : checkTreeNode 11 72 6 [0,0,1,5,4,0,3,0,0,2] [] [] t5263 = true := by
  decide +kernel
def t5262 : CertTree := (.advance 1 3 t15420)
theorem t5262_ok : checkTreeNode 11 72 6 [0,5,1,0,4,0,3,0,0,2] [] [] t5262 = true := by
  dsimp only [t5262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15420_ok]
  decide +kernel
def t5261 : CertTree := (.branch false t15414 [(1,t15415),(3,t15416),(5,t15417),(7,t15418),(8,t15419)])
theorem t5261_ok : checkTreeNode 11 72 6 [5,0,1,0,4,0,3,0,0,2] [] [] t5261 = true := by
  dsimp only [t5261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15414_ok,t15415_ok,t15416_ok,t15417_ok,t15418_ok,t15419_ok]
  decide +kernel
def t5260 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t5260_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,3,0,0,2] [5] [] t5260 = true := by
  decide +kernel
def t1393 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa89e31062cb),(2,p 0x54a4a0aa279a2906249),(2,p 0x1529281e79a29081c7),(1,p 0x29291e6962108145),(9,p 0x3)] [])
theorem t1393_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,0,3,0,2] [4] [] t1393 = true := by
  decide +kernel
def t1392 : CertTree := (.branch false t5274 [(0,t5275),(1,t5276),(3,t5277),(4,t5278),(5,t5279),(7,t5280)])
theorem t1392_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,3,0,4,2] [] [] t1392 = true := by
  dsimp only [t1392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5274_ok,t5275_ok,t5276_ok,t5277_ok,t5278_ok,t5279_ok,t5280_ok]
  decide +kernel
def t1391 : CertTree := (.dual 10002 [(667,p 0x2a525029272289a29062c9),(333,p 0x2a52502927228962906249),(333,p 0x2a52502927227962906249),(334,p 0x2a525029272279221061c7)] [])
theorem t1391_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,3,4,0,2] [] [] t1391 = true := by
  decide +kernel
def t1390 : CertTree := (.branch false t5267 [(0,t5268),(1,t5269),(3,t5270),(4,t5271),(7,t5272),(8,t5273)])
theorem t1390_ok : checkTreeNode 11 72 5 [0,0,1,0,0,4,3,0,0,2] [] [] t1390 = true := by
  dsimp only [t1390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5267_ok,t5268_ok,t5269_ok,t5270_ok,t5271_ok,t5272_ok,t5273_ok]
  decide +kernel
def t1389 : CertTree := (.branch false t5260 [(0,t5261),(1,t5262),(3,t5263),(5,t5264),(7,t5265),(8,t5266)])
theorem t1389_ok : checkTreeNode 11 72 5 [0,0,1,0,4,0,3,0,0,2] [] [] t1389 = true := by
  dsimp only [t1389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5260_ok,t5261_ok,t5262_ok,t5263_ok,t5264_ok,t5265_ok,t5266_ok]
  decide +kernel
end Pure11L72
