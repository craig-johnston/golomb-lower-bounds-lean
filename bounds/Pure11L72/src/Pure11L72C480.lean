import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230431 : CertTree := (.conflictDup 2 4 7 9)
theorem t230431_ok : checkTreeNode 11 72 19 [1,10,3,18,7,5,4,15,6,2] [17] [] t230431 = true := by
  decide +kernel
def t230430 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230430_ok : checkTreeNode 11 72 19 [1,10,3,0,7,5,4,15,6,2] [18,17] [] t230430 = true := by
  decide +kernel
def t230039 : CertTree := (.conflictDup 2 5 6 10)
theorem t230039_ok : checkTreeNode 11 72 18 [1,10,3,17,7,5,4,15,6,2] [] [] t230039 = true := by
  decide +kernel
def t230038 : CertTree := (.branch false t230430 [(3,t230431)])
theorem t230038_ok : checkTreeNode 11 72 18 [1,10,3,0,7,5,4,15,6,2] [17] [] t230038 = true := by
  dsimp only [t230038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230430_ok,t230431_ok]
  decide +kernel
def t230037 : CertTree := (.conflictDup 2 5 7 10)
theorem t230037_ok : checkTreeNode 11 72 18 [1,10,3,15,7,5,4,17,6,2] [] [] t230037 = true := by
  decide +kernel
def t230036 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t230036_ok : checkTreeNode 11 72 18 [1,10,3,15,7,5,4,0,6,2] [17] [] t230036 = true := by
  decide +kernel
def t229091 : CertTree := (.branch false t230038 [(3,t230039)])
theorem t229091_ok : checkTreeNode 11 72 17 [1,10,3,0,7,5,4,15,6,2] [] [] t229091 = true := by
  dsimp only [t229091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230038_ok,t230039_ok]
  decide +kernel
def t229090 : CertTree := (.branch false t230036 [(7,t230037)])
theorem t229090_ok : checkTreeNode 11 72 17 [1,10,3,15,7,5,4,0,6,2] [] [] t229090 = true := by
  dsimp only [t229090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230036_ok,t230037_ok]
  decide +kernel
def t226911 : CertTree := (.advance 4 7 t229091)
theorem t226911_ok : checkTreeNode 11 72 16 [1,10,3,0,7,5,4,15,6,2] [] [] t226911 = true := by
  dsimp only [t226911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229091_ok]
  decide +kernel
def t226910 : CertTree := (.advance 4 7 t229090)
theorem t226910_ok : checkTreeNode 11 72 16 [1,10,3,15,7,5,4,0,6,2] [] [] t226910 = true := by
  dsimp only [t226910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229090_ok]
  decide +kernel
def t226909 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t226909_ok : checkTreeNode 11 72 16 [1,10,3,0,7,5,4,0,6,2] [15] [] t226909 = true := by
  decide +kernel
def t226908 : CertTree := (.conflictDup 2 5 7 10)
theorem t226908_ok : checkTreeNode 11 72 16 [1,5,3,15,7,10,4,12,11,2] [] [] t226908 = true := by
  decide +kernel
def t226907 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t226907_ok : checkTreeNode 11 72 16 [1,5,3,0,7,10,4,12,11,2] [15] [] t226907 = true := by
  decide +kernel
def t222739 : CertTree := (.branch false t226909 [(3,t226910),(7,t226911)])
theorem t222739_ok : checkTreeNode 11 72 15 [1,10,3,0,7,5,4,0,6,2] [] [] t222739 = true := by
  dsimp only [t222739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226909_ok,t226910_ok,t226911_ok]
  decide +kernel
def t222738 : CertTree := (.conflictDup 4 6 7 9)
theorem t222738_ok : checkTreeNode 11 72 15 [1,6,3,0,5,14,4,8,11,2] [] [] t222738 = true := by
  decide +kernel
def t222737 : CertTree := (.conflictDup 3 5 7 9)
theorem t222737_ok : checkTreeNode 11 72 15 [1,6,3,14,5,0,4,8,11,2] [] [] t222737 = true := by
  decide +kernel
def t222736 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t222736_ok : checkTreeNode 11 72 15 [1,6,3,0,5,0,4,8,11,2] [14] [] t222736 = true := by
  decide +kernel
def t222735 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222735_ok : checkTreeNode 11 72 15 [1,6,3,0,5,8,4,11,14,2] [] [] t222735 = true := by
  decide +kernel
def t222734 : CertTree := (.conflictDup 1 4 5 8)
theorem t222734_ok : checkTreeNode 11 72 15 [1,6,3,14,5,8,4,11,0,2] [] [] t222734 = true := by
  decide +kernel
def t222733 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t222733_ok : checkTreeNode 11 72 15 [1,6,3,0,5,8,4,11,0,2] [14] [] t222733 = true := by
  decide +kernel
def t222732 : CertTree := (.conflictDup 4 6 7 10)
theorem t222732_ok : checkTreeNode 11 72 15 [1,5,3,12,10,13,4,7,14,2] [] [] t222732 = true := by
  decide +kernel
def t222731 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t222731_ok : checkTreeNode 11 72 15 [1,5,3,12,10,13,4,7,0,2] [14] [] t222731 = true := by
  decide +kernel
def t222730 : CertTree := (.conflictDup 0 4 7 10)
theorem t222730_ok : checkTreeNode 11 72 15 [1,5,3,14,7,13,4,11,10,2] [] [] t222730 = true := by
  decide +kernel
def t222729 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222729_ok : checkTreeNode 11 72 15 [1,5,3,0,7,13,4,11,10,2] [14] [] t222729 = true := by
  decide +kernel
def t222728 : CertTree := (.conflictDup 0 4 7 9)
theorem t222728_ok : checkTreeNode 11 72 15 [1,5,3,14,7,11,4,13,10,2] [] [] t222728 = true := by
  decide +kernel
def t222727 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222727_ok : checkTreeNode 11 72 15 [1,5,3,0,7,11,4,13,10,2] [14] [] t222727 = true := by
  decide +kernel
def t222726 : CertTree := (.branch false t226907 [(3,t226908)])
theorem t222726_ok : checkTreeNode 11 72 15 [1,5,3,0,7,10,4,12,11,2] [] [] t222726 = true := by
  dsimp only [t222726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226907_ok,t226908_ok]
  decide +kernel
def t212978 : CertTree := (.conflictDup 4 6 7 10)
theorem t212978_ok : checkTreeNode 11 72 14 [1,7,3,0,6,13,4,5,12,2] [] [] t212978 = true := by
  decide +kernel
def t212977 : CertTree := (.conflictDup 3 5 7 10)
theorem t212977_ok : checkTreeNode 11 72 14 [1,7,3,13,6,0,4,5,12,2] [] [] t212977 = true := by
  decide +kernel
def t212976 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t212976_ok : checkTreeNode 11 72 14 [1,7,3,0,6,0,4,5,12,2] [13] [] t212976 = true := by
  decide +kernel
def t212975 : CertTree := (.conflictDup 4 6 7 9)
theorem t212975_ok : checkTreeNode 11 72 14 [1,7,3,0,6,12,4,5,13,2] [] [] t212975 = true := by
  decide +kernel
def t212974 : CertTree := (.conflictDup 2 4 5 7)
theorem t212974_ok : checkTreeNode 11 72 14 [1,7,3,13,6,12,4,5,0,2] [] [] t212974 = true := by
  decide +kernel
def t212973 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t212973_ok : checkTreeNode 11 72 14 [1,7,3,0,6,12,4,5,0,2] [13] [] t212973 = true := by
  decide +kernel
def t212972 : CertTree := (.conflictDup 2 4 8 10)
theorem t212972_ok : checkTreeNode 11 72 14 [1,7,3,12,6,0,4,5,13,2] [] [] t212972 = true := by
  decide +kernel
def t212971 : CertTree := (.conflictDup 1 4 5 8)
theorem t212971_ok : checkTreeNode 11 72 14 [1,7,3,12,6,13,4,5,0,2] [] [] t212971 = true := by
  decide +kernel
def t212970 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t212970_ok : checkTreeNode 11 72 14 [1,7,3,12,6,0,4,5,0,2] [13] [] t212970 = true := by
  decide +kernel
def t212969 : CertTree := (.advance 0 3 t222739)
theorem t212969_ok : checkTreeNode 11 72 14 [1,10,3,0,7,5,4,0,6,2] [] [] t212969 = true := by
  dsimp only [t212969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222739_ok]
  decide +kernel
def t212968 : CertTree := (.conflictDup 1 4 7 10)
theorem t212968_ok : checkTreeNode 11 72 14 [1,11,3,7,0,5,4,13,6,2] [] [] t212968 = true := by
  decide +kernel
def t212967 : CertTree := (.conflictDup 0 4 4 7)
theorem t212967_ok : checkTreeNode 11 72 14 [1,11,3,7,13,5,4,0,6,2] [] [] t212967 = true := by
  decide +kernel
def t212966 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t212966_ok : checkTreeNode 11 72 14 [1,11,3,7,0,5,4,0,6,2] [13] [] t212966 = true := by
  decide +kernel
def t212965 : CertTree := (.branch false t222736 [(3,t222737),(5,t222738)])
theorem t212965_ok : checkTreeNode 11 72 14 [1,6,3,0,5,0,4,8,11,2] [] [] t212965 = true := by
  dsimp only [t212965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222736_ok,t222737_ok,t222738_ok]
  decide +kernel
def t212964 : CertTree := (.conflictDup 5 7 8 10)
theorem t212964_ok : checkTreeNode 11 72 14 [1,6,3,0,5,11,4,8,13,2] [] [] t212964 = true := by
  decide +kernel
def t212963 : CertTree := (.conflictDup 0 4 5 8)
theorem t212963_ok : checkTreeNode 11 72 14 [1,6,3,13,5,11,4,8,0,2] [] [] t212963 = true := by
  decide +kernel
def t212962 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t212962_ok : checkTreeNode 11 72 14 [1,6,3,0,5,11,4,8,0,2] [13] [] t212962 = true := by
  decide +kernel
def t212961 : CertTree := (.conflictDup 0 4 7 9)
theorem t212961_ok : checkTreeNode 11 72 14 [1,6,3,11,5,0,4,8,13,2] [] [] t212961 = true := by
  decide +kernel
def t212960 : CertTree := (.conflictDup 1 5 5 8)
theorem t212960_ok : checkTreeNode 11 72 14 [1,6,3,11,5,13,4,8,0,2] [] [] t212960 = true := by
  decide +kernel
def t212959 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t212959_ok : checkTreeNode 11 72 14 [1,6,3,11,5,0,4,8,0,2] [13] [] t212959 = true := by
  decide +kernel
def t212958 : CertTree := (.branch false t222733 [(3,t222734),(8,t222735)])
theorem t212958_ok : checkTreeNode 11 72 14 [1,6,3,0,5,8,4,11,0,2] [] [] t212958 = true := by
  dsimp only [t212958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222733_ok,t222734_ok,t222735_ok]
  decide +kernel
def t212957 : CertTree := (.conflictDup 0 4 7 9)
theorem t212957_ok : checkTreeNode 11 72 14 [1,11,3,5,0,6,4,13,7,2] [] [] t212957 = true := by
  decide +kernel
def t212956 : CertTree := (.conflictDup 1 4 4 6)
theorem t212956_ok : checkTreeNode 11 72 14 [1,11,3,5,13,6,4,0,7,2] [] [] t212956 = true := by
  decide +kernel
def t212955 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t212955_ok : checkTreeNode 11 72 14 [1,11,3,5,0,6,4,0,7,2] [13] [] t212955 = true := by
  decide +kernel
def t212954 : CertTree := (.conflictDup 4 6 7 10)
theorem t212954_ok : checkTreeNode 11 72 14 [1,5,3,0,10,12,4,7,13,2] [] [] t212954 = true := by
  decide +kernel
def t212953 : CertTree := (.conflictDup 3 5 5 8)
theorem t212953_ok : checkTreeNode 11 72 14 [1,5,3,13,10,12,4,7,0,2] [] [] t212953 = true := by
  decide +kernel
def t212952 : CertTree := (.dual 1 [] [])
theorem t212952_ok : checkTreeNode 11 72 14 [1,5,3,0,10,12,4,7,0,2] [13] [] t212952 = true := by
  decide +kernel
def t212951 : CertTree := (.conflictDup 2 4 8 10)
theorem t212951_ok : checkTreeNode 11 72 14 [1,5,3,12,10,0,4,7,13,2] [] [] t212951 = true := by
  decide +kernel
def t212950 : CertTree := (.branch false t222731 [(8,t222732)])
theorem t212950_ok : checkTreeNode 11 72 14 [1,5,3,12,10,13,4,7,0,2] [] [] t212950 = true := by
  dsimp only [t212950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222731_ok,t222732_ok]
  decide +kernel
def t212949 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t212949_ok : checkTreeNode 11 72 14 [1,5,3,12,10,0,4,7,0,2] [13] [] t212949 = true := by
  decide +kernel
def t212948 : CertTree := (.branch false t222729 [(3,t222730)])
theorem t212948_ok : checkTreeNode 11 72 14 [1,5,3,0,7,13,4,11,10,2] [] [] t212948 = true := by
  dsimp only [t212948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222729_ok,t222730_ok]
  decide +kernel
def t212947 : CertTree := (.conflictDup 2 5 7 10)
theorem t212947_ok : checkTreeNode 11 72 14 [1,5,3,13,7,0,4,11,10,2] [] [] t212947 = true := by
  decide +kernel
def t212946 : CertTree := (.dual 2 [(1,p 0x18c6122106)] [])
theorem t212946_ok : checkTreeNode 11 72 14 [1,5,3,0,7,0,4,11,10,2] [13] [] t212946 = true := by
  decide +kernel
def t212945 : CertTree := (.branch false t222727 [(3,t222728)])
theorem t212945_ok : checkTreeNode 11 72 14 [1,5,3,0,7,11,4,13,10,2] [] [] t212945 = true := by
  dsimp only [t212945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222727_ok,t222728_ok]
  decide +kernel
def t212944 : CertTree := (.conflictDup 0 4 4 7)
theorem t212944_ok : checkTreeNode 11 72 14 [1,5,3,13,7,11,4,0,10,2] [] [] t212944 = true := by
  decide +kernel
def t212943 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t212943_ok : checkTreeNode 11 72 14 [1,5,3,0,7,11,4,0,10,2] [13] [] t212943 = true := by
  decide +kernel
def t212942 : CertTree := (.conflictDup 0 5 6 9)
theorem t212942_ok : checkTreeNode 11 72 14 [1,5,3,11,7,0,4,13,10,2] [] [] t212942 = true := by
  decide +kernel
def t212941 : CertTree := (.conflictDup 0 4 4 6)
theorem t212941_ok : checkTreeNode 11 72 14 [1,5,3,11,7,13,4,0,10,2] [] [] t212941 = true := by
  decide +kernel
def t212940 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t212940_ok : checkTreeNode 11 72 14 [1,5,3,11,7,0,4,0,10,2] [13] [] t212940 = true := by
  decide +kernel
def t212939 : CertTree := (.advance 5 7 t222726)
theorem t212939_ok : checkTreeNode 11 72 14 [1,5,3,0,7,10,4,12,11,2] [] [] t212939 = true := by
  dsimp only [t212939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222726_ok]
  decide +kernel
def t193808 : CertTree := (.branch false t212976 [(3,t212977),(5,t212978)])
theorem t193808_ok : checkTreeNode 11 72 13 [1,7,3,0,6,0,4,5,12,2] [] [] t193808 = true := by
  dsimp only [t193808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212976_ok,t212977_ok,t212978_ok]
  decide +kernel
def t193807 : CertTree := (.branch false t212973 [(3,t212974),(8,t212975)])
theorem t193807_ok : checkTreeNode 11 72 13 [1,7,3,0,6,12,4,5,0,2] [] [] t193807 = true := by
  dsimp only [t193807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212973_ok,t212974_ok,t212975_ok]
  decide +kernel
def t193806 : CertTree := (.branch false t212970 [(5,t212971),(8,t212972)])
theorem t193806_ok : checkTreeNode 11 72 13 [1,7,3,12,6,0,4,5,0,2] [] [] t193806 = true := by
  dsimp only [t193806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212970_ok,t212971_ok,t212972_ok]
  decide +kernel
def t193805 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t193805_ok : checkTreeNode 11 72 13 [1,7,3,0,6,0,4,5,0,2] [12] [] t193805 = true := by
  decide +kernel
def t193804 : CertTree := (.advance 1 3 t212969)
theorem t193804_ok : checkTreeNode 11 72 13 [1,10,3,0,7,5,4,0,6,2] [] [] t193804 = true := by
  dsimp only [t193804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212969_ok]
  decide +kernel
def t193803 : CertTree := (.conflictDup 3 5 7 10)
theorem t193803_ok : checkTreeNode 11 72 13 [1,0,3,7,12,5,4,11,6,2] [] [] t193803 = true := by
  decide +kernel
def t193802 : CertTree := (.conflictDup 0 4 6 10)
theorem t193802_ok : checkTreeNode 11 72 13 [1,12,3,7,0,5,4,11,6,2] [] [] t193802 = true := by
  decide +kernel
def t193801 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193801_ok : checkTreeNode 11 72 13 [1,0,3,7,0,5,4,11,6,2] [12] [] t193801 = true := by
  decide +kernel
def t193800 : CertTree := (.conflictDup 4 7 7 10)
theorem t193800_ok : checkTreeNode 11 72 13 [1,0,3,7,11,5,4,12,6,2] [] [] t193800 = true := by
  decide +kernel
def t193799 : CertTree := (.conflictDup 0 3 4 6)
theorem t193799_ok : checkTreeNode 11 72 13 [1,12,3,7,11,5,4,0,6,2] [] [] t193799 = true := by
  decide +kernel
def t193798 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193798_ok : checkTreeNode 11 72 13 [1,0,3,7,11,5,4,0,6,2] [12] [] t193798 = true := by
  decide +kernel
def t193797 : CertTree := (.branch false t212966 [(4,t212967),(7,t212968)])
theorem t193797_ok : checkTreeNode 11 72 13 [1,11,3,7,0,5,4,0,6,2] [] [] t193797 = true := by
  dsimp only [t193797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212966_ok,t212967_ok,t212968_ok]
  decide +kernel
def t193796 : CertTree := (.advance 8 10 t212965)
theorem t193796_ok : checkTreeNode 11 72 13 [1,6,3,0,5,0,4,8,11,2] [] [] t193796 = true := by
  dsimp only [t193796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212965_ok]
  decide +kernel
def t193795 : CertTree := (.branch false t212962 [(3,t212963),(8,t212964)])
theorem t193795_ok : checkTreeNode 11 72 13 [1,6,3,0,5,11,4,8,0,2] [] [] t193795 = true := by
  dsimp only [t193795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212962_ok,t212963_ok,t212964_ok]
  decide +kernel
def t193794 : CertTree := (.branch false t212959 [(5,t212960),(8,t212961)])
theorem t193794_ok : checkTreeNode 11 72 13 [1,6,3,11,5,0,4,8,0,2] [] [] t193794 = true := by
  dsimp only [t193794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212959_ok,t212960_ok,t212961_ok]
  decide +kernel
def t193793 : CertTree := (.advance 4 6 t212958)
theorem t193793_ok : checkTreeNode 11 72 13 [1,6,3,0,5,8,4,11,0,2] [] [] t193793 = true := by
  dsimp only [t193793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212958_ok]
  decide +kernel
def t193792 : CertTree := (.conflictDup 2 5 7 10)
theorem t193792_ok : checkTreeNode 11 72 13 [1,0,3,5,12,6,4,11,7,2] [] [] t193792 = true := by
  decide +kernel
def t193791 : CertTree := (.conflictDup 1 4 7 10)
theorem t193791_ok : checkTreeNode 11 72 13 [1,12,3,5,0,6,4,11,7,2] [] [] t193791 = true := by
  decide +kernel
def t193790 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193790_ok : checkTreeNode 11 72 13 [1,0,3,5,0,6,4,11,7,2] [12] [] t193790 = true := by
  decide +kernel
def t193789 : CertTree := (.conflictDup 4 7 7 10)
theorem t193789_ok : checkTreeNode 11 72 13 [1,0,3,5,11,6,4,12,7,2] [] [] t193789 = true := by
  decide +kernel
def t193788 : CertTree := (.conflictDup 0 4 4 7)
theorem t193788_ok : checkTreeNode 11 72 13 [1,12,3,5,11,6,4,0,7,2] [] [] t193788 = true := by
  decide +kernel
def t193787 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193787_ok : checkTreeNode 11 72 13 [1,0,3,5,11,6,4,0,7,2] [12] [] t193787 = true := by
  decide +kernel
def t193786 : CertTree := (.branch false t212955 [(4,t212956),(7,t212957)])
theorem t193786_ok : checkTreeNode 11 72 13 [1,11,3,5,0,6,4,0,7,2] [] [] t193786 = true := by
  dsimp only [t193786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212955_ok,t212956_ok,t212957_ok]
  decide +kernel
def t193785 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t193785_ok : checkTreeNode 11 72 13 [1,5,3,0,10,0,4,7,12,2] [] [] t193785 = true := by
  decide +kernel
def t193784 : CertTree := (.branch false t212952 [(3,t212953),(8,t212954)])
theorem t193784_ok : checkTreeNode 11 72 13 [1,5,3,0,10,12,4,7,0,2] [] [] t193784 = true := by
  dsimp only [t193784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212952_ok,t212953_ok,t212954_ok]
  decide +kernel
def t193783 : CertTree := (.branch false t212949 [(5,t212950),(8,t212951)])
theorem t193783_ok : checkTreeNode 11 72 13 [1,5,3,12,10,0,4,7,0,2] [] [] t193783 = true := by
  dsimp only [t193783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212949_ok,t212950_ok,t212951_ok]
  decide +kernel
def t193782 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t193782_ok : checkTreeNode 11 72 13 [1,5,3,0,10,0,4,7,0,2] [12] [] t193782 = true := by
  decide +kernel
def t193781 : CertTree := (.branch false t212946 [(3,t212947),(5,t212948)])
theorem t193781_ok : checkTreeNode 11 72 13 [1,5,3,0,7,0,4,11,10,2] [] [] t193781 = true := by
  dsimp only [t193781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212946_ok,t212947_ok,t212948_ok]
  decide +kernel
def t193780 : CertTree := (.branch false t212943 [(3,t212944),(7,t212945)])
theorem t193780_ok : checkTreeNode 11 72 13 [1,5,3,0,7,11,4,0,10,2] [] [] t193780 = true := by
  dsimp only [t193780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212943_ok,t212944_ok,t212945_ok]
  decide +kernel
def t193779 : CertTree := (.branch false t212940 [(5,t212941),(7,t212942)])
theorem t193779_ok : checkTreeNode 11 72 13 [1,5,3,11,7,0,4,0,10,2] [] [] t193779 = true := by
  dsimp only [t193779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212940_ok,t212941_ok,t212942_ok]
  decide +kernel
def t193778 : CertTree := (.conflictDup 4 7 7 10)
theorem t193778_ok : checkTreeNode 11 72 13 [1,5,3,0,7,12,4,10,11,2] [] [] t193778 = true := by
  decide +kernel
def t193777 : CertTree := (.conflictDup 0 4 7 9)
theorem t193777_ok : checkTreeNode 11 72 13 [1,5,3,12,7,0,4,10,11,2] [] [] t193777 = true := by
  decide +kernel
def t193776 : CertTree := (.dual 2 [(1,p 0x18c6122106)] [])
theorem t193776_ok : checkTreeNode 11 72 13 [1,5,3,0,7,0,4,10,11,2] [12] [] t193776 = true := by
  decide +kernel
def t193775 : CertTree := (.conflictDup 6 8 8 10)
theorem t193775_ok : checkTreeNode 11 72 13 [1,5,3,0,7,11,4,10,12,2] [] [] t193775 = true := by
  decide +kernel
def t193774 : CertTree := (.conflictDup 2 4 5 7)
theorem t193774_ok : checkTreeNode 11 72 13 [1,5,3,12,7,11,4,10,0,2] [] [] t193774 = true := by
  decide +kernel
def t193773 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193773_ok : checkTreeNode 11 72 13 [1,5,3,0,7,11,4,10,0,2] [12] [] t193773 = true := by
  decide +kernel
def t193772 : CertTree := (.advance 8 10 t212939)
theorem t193772_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,4,12,11,2] [] [] t193772 = true := by
  dsimp only [t193772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212939_ok]
  decide +kernel
def t193771 : CertTree := (.conflictDup 0 4 4 7)
theorem t193771_ok : checkTreeNode 11 72 13 [1,5,3,12,7,10,4,0,11,2] [] [] t193771 = true := by
  decide +kernel
def t193770 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t193770_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,4,0,11,2] [12] [] t193770 = true := by
  decide +kernel
def t193769 : CertTree := (.conflictDup 5 7 8 10)
theorem t193769_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,4,11,12,2] [] [] t193769 = true := by
  decide +kernel
def t193768 : CertTree := (.conflictDup 2 4 6 8)
theorem t193768_ok : checkTreeNode 11 72 13 [1,5,3,12,7,10,4,11,0,2] [] [] t193768 = true := by
  decide +kernel
def t193767 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193767_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,4,11,0,2] [12] [] t193767 = true := by
  decide +kernel
def t164798 : CertTree := (.branch false t193805 [(3,t193806),(5,t193807),(8,t193808)])
theorem t164798_ok : checkTreeNode 11 72 12 [1,7,3,0,6,0,4,5,0,2] [] [] t164798 = true := by
  dsimp only [t164798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193805_ok,t193806_ok,t193807_ok,t193808_ok]
  decide +kernel
def t164797 : CertTree := (.conflictDup 3 5 7 9)
theorem t164797_ok : checkTreeNode 11 72 12 [1,0,3,10,7,5,4,11,6,2] [] [] t164797 = true := by
  decide +kernel
def t164796 : CertTree := (.conflictDup 0 2 4 6)
theorem t164796_ok : checkTreeNode 11 72 12 [1,11,3,10,7,5,4,0,6,2] [] [] t164796 = true := by
  decide +kernel
def t164795 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164795_ok : checkTreeNode 11 72 12 [1,0,3,10,7,5,4,0,6,2] [11] [] t164795 = true := by
  decide +kernel
def t164794 : CertTree := (.advance 4 6 t193804)
theorem t164794_ok : checkTreeNode 11 72 12 [1,10,3,0,7,5,4,0,6,2] [] [] t164794 = true := by
  dsimp only [t164794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193804_ok]
  decide +kernel
def t164793 : CertTree := (.branch false t193801 [(1,t193802),(4,t193803)])
theorem t164793_ok : checkTreeNode 11 72 12 [1,0,3,7,0,5,4,11,6,2] [] [] t164793 = true := by
  dsimp only [t164793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193801_ok,t193802_ok,t193803_ok]
  decide +kernel
def t164792 : CertTree := (.branch false t193798 [(1,t193799),(7,t193800)])
theorem t164792_ok : checkTreeNode 11 72 12 [1,0,3,7,11,5,4,0,6,2] [] [] t164792 = true := by
  dsimp only [t164792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193798_ok,t193799_ok,t193800_ok]
  decide +kernel
def t164791 : CertTree := (.advance 0 2 t193797)
theorem t164791_ok : checkTreeNode 11 72 12 [1,11,3,7,0,5,4,0,6,2] [] [] t164791 = true := by
  dsimp only [t164791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193797_ok]
  decide +kernel
def t164790 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t164790_ok : checkTreeNode 11 72 12 [1,0,3,7,0,5,4,0,6,2] [11] [] t164790 = true := by
  decide +kernel
def t164789 : CertTree := (.advance 6 8 t193796)
theorem t164789_ok : checkTreeNode 11 72 12 [1,6,3,0,5,0,4,8,11,2] [] [] t164789 = true := by
  dsimp only [t164789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193796_ok]
  decide +kernel
def t164788 : CertTree := (.advance 6 8 t193795)
theorem t164788_ok : checkTreeNode 11 72 12 [1,6,3,0,5,11,4,8,0,2] [] [] t164788 = true := by
  dsimp only [t164788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193795_ok]
  decide +kernel
def t164787 : CertTree := (.advance 6 8 t193794)
theorem t164787_ok : checkTreeNode 11 72 12 [1,6,3,11,5,0,4,8,0,2] [] [] t164787 = true := by
  dsimp only [t164787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193794_ok]
  decide +kernel
def t164786 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t164786_ok : checkTreeNode 11 72 12 [1,6,3,0,5,0,4,8,0,2] [11] [] t164786 = true := by
  decide +kernel
def t164785 : CertTree := (.conflictDup 4 6 8 10)
theorem t164785_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,4,0,11,2] [] [] t164785 = true := by
  decide +kernel
def t164784 : CertTree := (.advance 5 7 t193793)
theorem t164784_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,4,11,0,2] [] [] t164784 = true := by
  dsimp only [t164784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193793_ok]
  decide +kernel
def t164783 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t164783_ok : checkTreeNode 11 72 12 [1,6,3,11,5,8,4,0,0,2] [] [] t164783 = true := by
  decide +kernel
def t164782 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t164782_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,4,0,0,2] [11] [] t164782 = true := by
  decide +kernel
def t164781 : CertTree := (.conflictDup 5 7 7 10)
theorem t164781_ok : checkTreeNode 11 72 12 [1,0,3,5,0,11,4,6,7,2] [] [] t164781 = true := by
  decide +kernel
def t164780 : CertTree := (.conflictDup 2 5 6 10)
theorem t164780_ok : checkTreeNode 11 72 12 [1,0,3,5,11,0,4,6,7,2] [] [] t164780 = true := by
  decide +kernel
def t164779 : CertTree := (.conflictDup 0 3 7 10)
theorem t164779_ok : checkTreeNode 11 72 12 [1,11,3,5,0,0,4,6,7,2] [] [] t164779 = true := by
  decide +kernel
def t164778 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t164778_ok : checkTreeNode 11 72 12 [1,0,3,5,0,0,4,6,7,2] [11] [] t164778 = true := by
  decide +kernel
def t164777 : CertTree := (.branch false t193790 [(1,t193791),(4,t193792)])
theorem t164777_ok : checkTreeNode 11 72 12 [1,0,3,5,0,6,4,11,7,2] [] [] t164777 = true := by
  dsimp only [t164777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193790_ok,t193791_ok,t193792_ok]
  decide +kernel
def t164776 : CertTree := (.branch false t193787 [(1,t193788),(7,t193789)])
theorem t164776_ok : checkTreeNode 11 72 12 [1,0,3,5,11,6,4,0,7,2] [] [] t164776 = true := by
  dsimp only [t164776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193787_ok,t193788_ok,t193789_ok]
  decide +kernel
def t164775 : CertTree := (.advance 0 2 t193786)
theorem t164775_ok : checkTreeNode 11 72 12 [1,11,3,5,0,6,4,0,7,2] [] [] t164775 = true := by
  dsimp only [t164775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193786_ok]
  decide +kernel
def t164774 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t164774_ok : checkTreeNode 11 72 12 [1,0,3,5,0,6,4,0,7,2] [11] [] t164774 = true := by
  decide +kernel
def t164773 : CertTree := (.branch false t193782 [(3,t193783),(5,t193784),(8,t193785)])
theorem t164773_ok : checkTreeNode 11 72 12 [1,5,3,0,10,0,4,7,0,2] [] [] t164773 = true := by
  dsimp only [t164773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193782_ok,t193783_ok,t193784_ok,t193785_ok]
  decide +kernel
def t164772 : CertTree := (.advance 8 10 t193781)
theorem t164772_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,4,11,10,2] [] [] t164772 = true := by
  dsimp only [t164772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193781_ok]
  decide +kernel
def t164771 : CertTree := (.advance 8 10 t193780)
theorem t164771_ok : checkTreeNode 11 72 12 [1,5,3,0,7,11,4,0,10,2] [] [] t164771 = true := by
  dsimp only [t164771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193780_ok]
  decide +kernel
def t164770 : CertTree := (.advance 8 10 t193779)
theorem t164770_ok : checkTreeNode 11 72 12 [1,5,3,11,7,0,4,0,10,2] [] [] t164770 = true := by
  dsimp only [t164770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193779_ok]
  decide +kernel
def t164769 : CertTree := (.dual 8 [(1,p 0x2a420e3c631458a41842082102),(1,p 0x890838f18c5122106),(2,p 0x8420318c)] [])
theorem t164769_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,4,0,10,2] [11] [] t164769 = true := by
  decide +kernel
def t164768 : CertTree := (.branch false t193776 [(3,t193777),(5,t193778)])
theorem t164768_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,4,10,11,2] [] [] t164768 = true := by
  dsimp only [t164768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193776_ok,t193777_ok,t193778_ok]
  decide +kernel
def t164767 : CertTree := (.branch false t193773 [(3,t193774),(8,t193775)])
theorem t164767_ok : checkTreeNode 11 72 12 [1,5,3,0,7,11,4,10,0,2] [] [] t164767 = true := by
  dsimp only [t164767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193773_ok,t193774_ok,t193775_ok]
  decide +kernel
def t164766 : CertTree := (.conflictDup 2 4 6 8)
theorem t164766_ok : checkTreeNode 11 72 12 [1,5,3,11,7,0,4,10,0,2] [] [] t164766 = true := by
  decide +kernel
def t164765 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t164765_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,4,10,0,2] [11] [] t164765 = true := by
  decide +kernel
def t164764 : CertTree := (.branch false t193770 [(3,t193771),(7,t193772)])
theorem t164764_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,4,0,11,2] [] [] t164764 = true := by
  dsimp only [t164764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193770_ok,t193771_ok,t193772_ok]
  decide +kernel
def t164763 : CertTree := (.branch false t193767 [(3,t193768),(8,t193769)])
theorem t164763_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,4,11,0,2] [] [] t164763 = true := by
  dsimp only [t164763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193767_ok,t193768_ok,t193769_ok]
  decide +kernel
def t164762 : CertTree := (.conflictDup 2 4 5 7)
theorem t164762_ok : checkTreeNode 11 72 12 [1,5,3,11,7,10,4,0,0,2] [] [] t164762 = true := by
  decide +kernel
def t164761 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t164761_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,4,0,0,2] [11] [] t164761 = true := by
  decide +kernel
def t128184 : CertTree := (.advance 0 3 t164798)
theorem t128184_ok : checkTreeNode 11 72 11 [1,7,3,0,6,0,4,5,0,2] [] [] t128184 = true := by
  dsimp only [t128184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164798_ok]
  decide +kernel
def t128183 : CertTree := (.conflictDup 4 7 7 9)
theorem t128183_ok : checkTreeNode 11 72 11 [1,0,3,0,7,5,4,10,6,2] [] [] t128183 = true := by
  decide +kernel
def t128182 : CertTree := (.branch false t164795 [(1,t164796),(7,t164797)])
theorem t128182_ok : checkTreeNode 11 72 11 [1,0,3,10,7,5,4,0,6,2] [] [] t128182 = true := by
  dsimp only [t128182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164795_ok,t164796_ok,t164797_ok]
  decide +kernel
def t128181 : CertTree := (.advance 0 2 t164794)
theorem t128181_ok : checkTreeNode 11 72 11 [1,10,3,0,7,5,4,0,6,2] [] [] t128181 = true := by
  dsimp only [t128181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164794_ok]
  decide +kernel
def t128180 : CertTree := (.dual 10000 [(714,p 0x2a520e290610828f1c83122082),(1429,p 0x890838910830e1882)] [])
theorem t128180_ok : checkTreeNode 11 72 11 [1,0,3,0,7,5,4,0,6,2] [10] [] t128180 = true := by
  decide +kernel
def t128179 : CertTree := (.branch false t164790 [(1,t164791),(4,t164792),(7,t164793)])
theorem t128179_ok : checkTreeNode 11 72 11 [1,0,3,7,0,5,4,0,6,2] [] [] t128179 = true := by
  dsimp only [t128179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164790_ok,t164791_ok,t164792_ok,t164793_ok]
  decide +kernel
def t128178 : CertTree := (.branch false t164786 [(3,t164787),(5,t164788),(8,t164789)])
theorem t128178_ok : checkTreeNode 11 72 11 [1,6,3,0,5,0,4,8,0,2] [] [] t128178 = true := by
  dsimp only [t128178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164786_ok,t164787_ok,t164788_ok,t164789_ok]
  decide +kernel
def t128177 : CertTree := (.branch false t164782 [(3,t164783),(7,t164784),(8,t164785)])
theorem t128177_ok : checkTreeNode 11 72 11 [1,6,3,0,5,8,4,0,0,2] [] [] t128177 = true := by
  dsimp only [t128177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164782_ok,t164783_ok,t164784_ok,t164785_ok]
  decide +kernel
def t128176 : CertTree := (.branch false t164778 [(1,t164779),(4,t164780),(5,t164781)])
theorem t128176_ok : checkTreeNode 11 72 11 [1,0,3,5,0,0,4,6,7,2] [] [] t128176 = true := by
  dsimp only [t128176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164778_ok,t164779_ok,t164780_ok,t164781_ok]
  decide +kernel
def t128175 : CertTree := (.branch false t164774 [(1,t164775),(4,t164776),(7,t164777)])
theorem t128175_ok : checkTreeNode 11 72 11 [1,0,3,5,0,6,4,0,7,2] [] [] t128175 = true := by
  dsimp only [t128175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164774_ok,t164775_ok,t164776_ok,t164777_ok]
  decide +kernel
def t128174 : CertTree := (.conflictDup 2 5 6 8)
theorem t128174_ok : checkTreeNode 11 72 11 [1,0,3,5,6,0,4,10,7,2] [] [] t128174 = true := by
  decide +kernel
def t128173 : CertTree := (.conflictDup 2 5 5 7)
theorem t128173_ok : checkTreeNode 11 72 11 [1,0,3,5,6,10,4,0,7,2] [] [] t128173 = true := by
  decide +kernel
def t128172 : CertTree := (.conflictDup 0 2 3 5)
theorem t128172_ok : checkTreeNode 11 72 11 [1,10,3,5,6,0,4,0,7,2] [] [] t128172 = true := by
  decide +kernel
def t128171 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128171_ok : checkTreeNode 11 72 11 [1,0,3,5,6,0,4,0,7,2] [10] [] t128171 = true := by
  decide +kernel
def t128170 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t128170_ok : checkTreeNode 11 72 11 [1,5,3,0,0,0,4,7,10,2] [] [] t128170 = true := by
  decide +kernel
def t128169 : CertTree := (.dual 2 [(1,p 0xa4a45922106)] [])
theorem t128169_ok : checkTreeNode 11 72 11 [1,5,3,0,0,10,4,7,0,2] [] [] t128169 = true := by
  decide +kernel
def t128168 : CertTree := (.advance 6 8 t164773)
theorem t128168_ok : checkTreeNode 11 72 11 [1,5,3,0,10,0,4,7,0,2] [] [] t128168 = true := by
  dsimp only [t128168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164773_ok]
  decide +kernel
def t128167 : CertTree := (.dual 2 [(1,p 0x29291a294a),(1,p 0x1a294a)] [])
theorem t128167_ok : checkTreeNode 11 72 11 [1,5,3,10,0,0,4,7,0,2] [] [] t128167 = true := by
  decide +kernel
def t128166 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t128166_ok : checkTreeNode 11 72 11 [1,5,3,0,0,0,4,7,0,2] [10] [] t128166 = true := by
  decide +kernel
def t128165 : CertTree := (.branch false t164769 [(3,t164770),(5,t164771),(7,t164772)])
theorem t128165_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,4,0,10,2] [] [] t128165 = true := by
  dsimp only [t128165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164769_ok,t164770_ok,t164771_ok,t164772_ok]
  decide +kernel
def t128164 : CertTree := (.branch false t164765 [(3,t164766),(5,t164767),(8,t164768)])
theorem t128164_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,4,10,0,2] [] [] t128164 = true := by
  dsimp only [t128164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164765_ok,t164766_ok,t164767_ok,t164768_ok]
  decide +kernel
def t128163 : CertTree := (.branch false t164761 [(3,t164762),(7,t164763),(8,t164764)])
theorem t128163_ok : checkTreeNode 11 72 11 [1,5,3,0,7,10,4,0,0,2] [] [] t128163 = true := by
  dsimp only [t128163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164761_ok,t164762_ok,t164763_ok,t164764_ok]
  decide +kernel
def t128162 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t128162_ok : checkTreeNode 11 72 11 [1,5,3,10,7,0,4,0,0,2] [] [] t128162 = true := by
  decide +kernel
def t128161 : CertTree := (.dual 8 [(1,p 0xaaa520e44731468a41842082102),(1,p 0x2a42103463142108)] [])
theorem t128161_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,4,0,0,2] [10] [] t128161 = true := by
  decide +kernel
def t88723 : CertTree := (.advance 1 3 t128184)
theorem t88723_ok : checkTreeNode 11 72 10 [1,7,3,0,6,0,4,5,0,2] [] [] t88723 = true := by
  dsimp only [t88723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128184_ok]
  decide +kernel
def t88722 : CertTree := (.branch false t128180 [(1,t128181),(3,t128182),(7,t128183)])
theorem t88722_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,4,0,6,2] [] [] t88722 = true := by
  dsimp only [t88722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128180_ok,t128181_ok,t128182_ok,t128183_ok]
  decide +kernel
def t88721 : CertTree := (.advance 2 4 t128179)
theorem t88721_ok : checkTreeNode 11 72 10 [1,0,3,7,0,5,4,0,6,2] [] [] t88721 = true := by
  dsimp only [t88721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128179_ok]
  decide +kernel
def t88720 : CertTree := (.conflictDup 5 7 7 9)
theorem t88720_ok : checkTreeNode 11 72 10 [1,0,3,0,5,9,4,7,6,2] [] [] t88720 = true := by
  decide +kernel
def t88719 : CertTree := (.conflictDup 2 5 6 9)
theorem t88719_ok : checkTreeNode 11 72 10 [1,0,3,9,5,0,4,7,6,2] [] [] t88719 = true := by
  decide +kernel
def t88718 : CertTree := (.conflictDup 0 3 7 9)
theorem t88718_ok : checkTreeNode 11 72 10 [1,9,3,0,5,0,4,7,6,2] [] [] t88718 = true := by
  decide +kernel
def t88717 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88717_ok : checkTreeNode 11 72 10 [1,0,3,0,5,0,4,7,6,2] [9] [] t88717 = true := by
  decide +kernel
def t88716 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t88716_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,4,9,6,2] [] [] t88716 = true := by
  decide +kernel
def t88715 : CertTree := (.conflictDup 2 4 4 6)
theorem t88715_ok : checkTreeNode 11 72 10 [1,0,3,9,5,7,4,0,6,2] [] [] t88715 = true := by
  decide +kernel
def t88714 : CertTree := (.conflictDup 1 3 4 6)
theorem t88714_ok : checkTreeNode 11 72 10 [1,9,3,0,5,7,4,0,6,2] [] [] t88714 = true := by
  decide +kernel
def t88713 : CertTree := (.dual 9998 [(517,p 0x2a520e290612828f1c83162882),(862,p 0xa92838b10830e1882),(1207,p 0x10840a1082)] [])
theorem t88713_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,4,0,6,2] [9] [] t88713 = true := by
  decide +kernel
def t88712 : CertTree := (.conflictDup 2 5 7 9)
theorem t88712_ok : checkTreeNode 11 72 10 [1,0,3,7,5,0,4,9,6,2] [] [] t88712 = true := by
  decide +kernel
def t88711 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t88711_ok : checkTreeNode 11 72 10 [1,0,3,7,5,9,4,0,6,2] [] [] t88711 = true := by
  decide +kernel
def t88710 : CertTree := (.conflictDup 1 3 3 5)
theorem t88710_ok : checkTreeNode 11 72 10 [1,9,3,7,5,0,4,0,6,2] [] [] t88710 = true := by
  decide +kernel
def t88709 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t88709_ok : checkTreeNode 11 72 10 [1,0,3,7,5,0,4,0,6,2] [9] [] t88709 = true := by
  decide +kernel
def t88708 : CertTree := (.advance 0 3 t128178)
theorem t88708_ok : checkTreeNode 11 72 10 [1,6,3,0,5,0,4,8,0,2] [] [] t88708 = true := by
  dsimp only [t88708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128178_ok]
  decide +kernel
def t88707 : CertTree := (.advance 0 3 t128177)
theorem t88707_ok : checkTreeNode 11 72 10 [1,6,3,0,5,8,4,0,0,2] [] [] t88707 = true := by
  dsimp only [t88707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128177_ok]
  decide +kernel
def t88706 : CertTree := (.advance 6 8 t128176)
theorem t88706_ok : checkTreeNode 11 72 10 [1,0,3,5,0,0,4,6,7,2] [] [] t88706 = true := by
  dsimp only [t88706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128176_ok]
  decide +kernel
def t88705 : CertTree := (.conflictDup 5 7 8 10)
theorem t88705_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,4,6,9,2] [] [] t88705 = true := by
  decide +kernel
def t88704 : CertTree := (.conflictDup 2 5 5 8)
theorem t88704_ok : checkTreeNode 11 72 10 [1,0,3,5,9,7,4,6,0,2] [] [] t88704 = true := by
  decide +kernel
def t88703 : CertTree := (.conflictDup 0 2 6 8)
theorem t88703_ok : checkTreeNode 11 72 10 [1,9,3,5,0,7,4,6,0,2] [] [] t88703 = true := by
  decide +kernel
def t88702 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88702_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,4,6,0,2] [9] [] t88702 = true := by
  decide +kernel
def t88701 : CertTree := (.conflictDup 2 5 7 9)
theorem t88701_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,4,6,9,2] [] [] t88701 = true := by
  decide +kernel
def t88700 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t88700_ok : checkTreeNode 11 72 10 [1,0,3,5,7,9,4,6,0,2] [] [] t88700 = true := by
  decide +kernel
def t88699 : CertTree := (.conflictDup 0 2 6 8)
theorem t88699_ok : checkTreeNode 11 72 10 [1,9,3,5,7,0,4,6,0,2] [] [] t88699 = true := by
  decide +kernel
def t88698 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t88698_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,4,6,0,2] [9] [] t88698 = true := by
  decide +kernel
def t88697 : CertTree := (.advance 5 7 t128175)
theorem t88697_ok : checkTreeNode 11 72 10 [1,0,3,5,0,6,4,0,7,2] [] [] t88697 = true := by
  dsimp only [t88697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128175_ok]
  decide +kernel
def t88696 : CertTree := (.conflictDup 6 8 8 10)
theorem t88696_ok : checkTreeNode 11 72 10 [1,0,3,5,0,6,4,7,9,2] [] [] t88696 = true := by
  decide +kernel
def t88695 : CertTree := (.conflictDup 2 5 5 8)
theorem t88695_ok : checkTreeNode 11 72 10 [1,0,3,5,9,6,4,7,0,2] [] [] t88695 = true := by
  decide +kernel
def t88694 : CertTree := (.conflictDup 1 4 5 8)
theorem t88694_ok : checkTreeNode 11 72 10 [1,9,3,5,0,6,4,7,0,2] [] [] t88694 = true := by
  decide +kernel
def t88693 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t88693_ok : checkTreeNode 11 72 10 [1,0,3,5,0,6,4,7,0,2] [9] [] t88693 = true := by
  decide +kernel
def t88692 : CertTree := (.branch false t128171 [(1,t128172),(5,t128173),(7,t128174)])
theorem t88692_ok : checkTreeNode 11 72 10 [1,0,3,5,6,0,4,0,7,2] [] [] t88692 = true := by
  dsimp only [t88692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128171_ok,t128172_ok,t128173_ok,t128174_ok]
  decide +kernel
def t88691 : CertTree := (.branch false t128166 [(3,t128167),(4,t128168),(5,t128169),(8,t128170)])
theorem t88691_ok : checkTreeNode 11 72 10 [1,5,3,0,0,0,4,7,0,2] [] [] t88691 = true := by
  dsimp only [t88691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128166_ok,t128167_ok,t128168_ok,t128169_ok,t128170_ok]
  decide +kernel
def t88690 : CertTree := (.branch false t128161 [(3,t128162),(5,t128163),(7,t128164),(8,t128165)])
theorem t88690_ok : checkTreeNode 11 72 10 [1,5,3,0,7,0,4,0,0,2] [] [] t88690 = true := by
  dsimp only [t88690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128161_ok,t128162_ok,t128163_ok,t128164_ok,t128165_ok]
  decide +kernel
def t53263 : CertTree := (.conflictDup 5 7 8 10)
theorem t53263_ok : checkTreeNode 11 72 9 [1,0,3,0,7,6,4,5,8,2] [] [] t53263 = true := by
  decide +kernel
def t53262 : CertTree := (.conflictDup 3 5 5 8)
theorem t53262_ok : checkTreeNode 11 72 9 [1,0,3,8,7,6,4,5,0,2] [] [] t53262 = true := by
  decide +kernel
def t53261 : CertTree := (.conflictDup 0 2 6 8)
theorem t53261_ok : checkTreeNode 11 72 9 [1,8,3,0,7,6,4,5,0,2] [] [] t53261 = true := by
  decide +kernel
def t53260 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53260_ok : checkTreeNode 11 72 9 [1,0,3,0,7,6,4,5,0,2] [8] [] t53260 = true := by
  decide +kernel
def t53259 : CertTree := (.conflictDup 4 6 7 9)
theorem t53259_ok : checkTreeNode 11 72 9 [1,0,3,0,6,7,4,5,8,2] [] [] t53259 = true := by
  decide +kernel
def t53258 : CertTree := (.conflictDup 2 4 5 7)
theorem t53258_ok : checkTreeNode 11 72 9 [1,0,3,8,6,7,4,5,0,2] [] [] t53258 = true := by
  decide +kernel
def t53257 : CertTree := (.conflictDup 0 2 6 8)
theorem t53257_ok : checkTreeNode 11 72 9 [1,8,3,0,6,7,4,5,0,2] [] [] t53257 = true := by
  decide +kernel
def t53256 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53256_ok : checkTreeNode 11 72 9 [1,0,3,0,6,7,4,5,0,2] [8] [] t53256 = true := by
  decide +kernel
def t53255 : CertTree := (.conflictDup 2 4 8 10)
theorem t53255_ok : checkTreeNode 11 72 9 [1,0,3,7,6,0,4,5,8,2] [] [] t53255 = true := by
  decide +kernel
def t53254 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t53254_ok : checkTreeNode 11 72 9 [1,0,3,7,6,8,4,5,0,2] [] [] t53254 = true := by
  decide +kernel
def t53253 : CertTree := (.conflictDup 0 2 6 8)
theorem t53253_ok : checkTreeNode 11 72 9 [1,8,3,7,6,0,4,5,0,2] [] [] t53253 = true := by
  decide +kernel
def t53252 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t53252_ok : checkTreeNode 11 72 9 [1,0,3,7,6,0,4,5,0,2] [8] [] t53252 = true := by
  decide +kernel
def t53251 : CertTree := (.advance 6 8 t88723)
theorem t53251_ok : checkTreeNode 11 72 9 [1,7,3,0,6,0,4,5,0,2] [] [] t53251 = true := by
  dsimp only [t53251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88723_ok]
  decide +kernel
def t53250 : CertTree := (.advance 5 7 t88722)
theorem t53250_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,4,0,6,2] [] [] t53250 = true := by
  dsimp only [t53250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88722_ok]
  decide +kernel
def t53249 : CertTree := (.advance 5 7 t88721)
theorem t53249_ok : checkTreeNode 11 72 9 [1,0,3,7,0,5,4,0,6,2] [] [] t53249 = true := by
  dsimp only [t53249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88721_ok]
  decide +kernel
def t53248 : CertTree := (.conflictDup 6 8 8 10)
theorem t53248_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,4,6,8,2] [] [] t53248 = true := by
  decide +kernel
def t53247 : CertTree := (.conflictDup 3 5 5 8)
theorem t53247_ok : checkTreeNode 11 72 9 [1,0,3,8,7,5,4,6,0,2] [] [] t53247 = true := by
  decide +kernel
def t53246 : CertTree := (.conflictDup 0 2 5 7)
theorem t53246_ok : checkTreeNode 11 72 9 [1,8,3,0,7,5,4,6,0,2] [] [] t53246 = true := by
  decide +kernel
def t53245 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53245_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,4,6,0,2] [8] [] t53245 = true := by
  decide +kernel
def t53244 : CertTree := (.branch false t88717 [(1,t88718),(3,t88719),(5,t88720)])
theorem t53244_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,4,7,6,2] [] [] t53244 = true := by
  dsimp only [t53244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88717_ok,t88718_ok,t88719_ok,t88720_ok]
  decide +kernel
def t53243 : CertTree := (.branch false t88713 [(1,t88714),(3,t88715),(7,t88716)])
theorem t53243_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,4,0,6,2] [] [] t53243 = true := by
  dsimp only [t53243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88713_ok,t88714_ok,t88715_ok,t88716_ok]
  decide +kernel
def t53242 : CertTree := (.branch false t88709 [(1,t88710),(5,t88711),(7,t88712)])
theorem t53242_ok : checkTreeNode 11 72 9 [1,0,3,7,5,0,4,0,6,2] [] [] t53242 = true := by
  dsimp only [t53242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88709_ok,t88710_ok,t88711_ok,t88712_ok]
  decide +kernel
def t53241 : CertTree := (.conflictDup 4 6 7 9)
theorem t53241_ok : checkTreeNode 11 72 9 [1,0,3,0,5,8,4,6,7,2] [] [] t53241 = true := by
  decide +kernel
def t53240 : CertTree := (.conflictDup 3 5 7 9)
theorem t53240_ok : checkTreeNode 11 72 9 [1,0,3,8,5,0,4,6,7,2] [] [] t53240 = true := by
  decide +kernel
def t53239 : CertTree := (.conflictDup 0 2 8 10)
theorem t53239_ok : checkTreeNode 11 72 9 [1,8,3,0,5,0,4,6,7,2] [] [] t53239 = true := by
  decide +kernel
def t53238 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t53238_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,4,6,7,2] [8] [] t53238 = true := by
  decide +kernel
def t53237 : CertTree := (.conflictDup 6 8 8 10)
theorem t53237_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,4,6,8,2] [] [] t53237 = true := by
  decide +kernel
def t53236 : CertTree := (.conflictDup 2 4 5 7)
theorem t53236_ok : checkTreeNode 11 72 9 [1,0,3,8,5,7,4,6,0,2] [] [] t53236 = true := by
  decide +kernel
def t53235 : CertTree := (.conflictDup 1 3 5 7)
theorem t53235_ok : checkTreeNode 11 72 9 [1,8,3,0,5,7,4,6,0,2] [] [] t53235 = true := by
  decide +kernel
def t53234 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53234_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,4,6,0,2] [8] [] t53234 = true := by
  decide +kernel
def t53233 : CertTree := (.conflictDup 4 7 7 9)
theorem t53233_ok : checkTreeNode 11 72 9 [1,0,3,0,5,6,4,8,7,2] [] [] t53233 = true := by
  decide +kernel
def t53232 : CertTree := (.conflictDup 2 4 4 6)
theorem t53232_ok : checkTreeNode 11 72 9 [1,0,3,8,5,6,4,0,7,2] [] [] t53232 = true := by
  decide +kernel
def t53231 : CertTree := (.conflictDup 0 2 8 10)
theorem t53231_ok : checkTreeNode 11 72 9 [1,8,3,0,5,6,4,0,7,2] [] [] t53231 = true := by
  decide +kernel
def t53230 : CertTree := (.dual 5000 [(347,p 0x2a520e290610828f1883122082),(139,p 0x15290714830d1483122082),(139,p 0x4a1010840e1882),(764,p 0x10840a1082)] [])
theorem t53230_ok : checkTreeNode 11 72 9 [1,0,3,0,5,6,4,0,7,2] [8] [] t53230 = true := by
  decide +kernel
def t53229 : CertTree := (.conflictDup 0 3 8 10)
theorem t53229_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,4,0,8,2] [] [] t53229 = true := by
  decide +kernel
def t53228 : CertTree := (.advance 1 3 t88708)
theorem t53228_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,4,8,0,2] [] [] t53228 = true := by
  dsimp only [t53228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88708_ok]
  decide +kernel
def t53227 : CertTree := (.advance 1 3 t88707)
theorem t53227_ok : checkTreeNode 11 72 9 [1,6,3,0,5,8,4,0,0,2] [] [] t53227 = true := by
  dsimp only [t53227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88707_ok]
  decide +kernel
def t53226 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t53226_ok : checkTreeNode 11 72 9 [1,6,3,8,5,0,4,0,0,2] [] [] t53226 = true := by
  decide +kernel
def t53225 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t53225_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,4,0,0,2] [8] [] t53225 = true := by
  decide +kernel
def t53224 : CertTree := (.advance 8 10 t88706)
theorem t53224_ok : checkTreeNode 11 72 9 [1,0,3,5,0,0,4,6,7,2] [] [] t53224 = true := by
  dsimp only [t53224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88706_ok]
  decide +kernel
def t53223 : CertTree := (.branch false t88702 [(1,t88703),(4,t88704),(8,t88705)])
theorem t53223_ok : checkTreeNode 11 72 9 [1,0,3,5,0,7,4,6,0,2] [] [] t53223 = true := by
  dsimp only [t53223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88702_ok,t88703_ok,t88704_ok,t88705_ok]
  decide +kernel
def t53222 : CertTree := (.branch false t88698 [(1,t88699),(5,t88700),(8,t88701)])
theorem t53222_ok : checkTreeNode 11 72 9 [1,0,3,5,7,0,4,6,0,2] [] [] t53222 = true := by
  dsimp only [t53222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88698_ok,t88699_ok,t88700_ok,t88701_ok]
  decide +kernel
def t53221 : CertTree := (.advance 8 10 t88697)
theorem t53221_ok : checkTreeNode 11 72 9 [1,0,3,5,0,6,4,0,7,2] [] [] t53221 = true := by
  dsimp only [t53221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88697_ok]
  decide +kernel
def t53220 : CertTree := (.branch false t88693 [(1,t88694),(4,t88695),(8,t88696)])
theorem t53220_ok : checkTreeNode 11 72 9 [1,0,3,5,0,6,4,7,0,2] [] [] t53220 = true := by
  dsimp only [t53220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88693_ok,t88694_ok,t88695_ok,t88696_ok]
  decide +kernel
def t53219 : CertTree := (.advance 8 10 t88692)
theorem t53219_ok : checkTreeNode 11 72 9 [1,0,3,5,6,0,4,0,7,2] [] [] t53219 = true := by
  dsimp only [t53219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88692_ok]
  decide +kernel
def t53218 : CertTree := (.advance 0 3 t88691)
theorem t53218_ok : checkTreeNode 11 72 9 [1,5,3,0,0,0,4,7,0,2] [] [] t53218 = true := by
  dsimp only [t53218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88691_ok]
  decide +kernel
def t53217 : CertTree := (.advance 0 3 t88690)
theorem t53217_ok : checkTreeNode 11 72 9 [1,5,3,0,7,0,4,0,0,2] [] [] t53217 = true := by
  dsimp only [t53217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88690_ok]
  decide +kernel
def t27292 : CertTree := (.conflictDup 6 8 8 10)
theorem t27292_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,4,5,7,2] [] [] t27292 = true := by
  decide +kernel
def t27291 : CertTree := (.branch false t53260 [(1,t53261),(3,t53262),(8,t53263)])
theorem t27291_ok : checkTreeNode 11 72 8 [1,0,3,0,7,6,4,5,0,2] [] [] t27291 = true := by
  dsimp only [t27291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53260_ok,t53261_ok,t53262_ok,t53263_ok]
  decide +kernel
def t27290 : CertTree := (.conflictDup 2 4 5 7)
theorem t27290_ok : checkTreeNode 11 72 8 [1,0,3,7,0,6,4,5,0,2] [] [] t27290 = true := by
  decide +kernel
def t27289 : CertTree := (.conflictDup 1 3 5 7)
theorem t27289_ok : checkTreeNode 11 72 8 [1,7,3,0,0,6,4,5,0,2] [] [] t27289 = true := by
  decide +kernel
def t27288 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t27288_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,4,5,0,2] [7] [] t27288 = true := by
  decide +kernel
def t27287 : CertTree := (.conflictDup 6 8 8 10)
theorem t27287_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,4,5,7,2] [] [] t27287 = true := by
  decide +kernel
def t27286 : CertTree := (.branch false t53256 [(1,t53257),(3,t53258),(8,t53259)])
theorem t27286_ok : checkTreeNode 11 72 8 [1,0,3,0,6,7,4,5,0,2] [] [] t27286 = true := by
  dsimp only [t27286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53256_ok,t53257_ok,t53258_ok,t53259_ok]
  decide +kernel
def t27285 : CertTree := (.branch false t53252 [(1,t53253),(5,t53254),(8,t53255)])
theorem t27285_ok : checkTreeNode 11 72 8 [1,0,3,7,6,0,4,5,0,2] [] [] t27285 = true := by
  dsimp only [t27285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53252_ok,t53253_ok,t53254_ok,t53255_ok]
  decide +kernel
def t27284 : CertTree := (.advance 0 2 t53251)
theorem t27284_ok : checkTreeNode 11 72 8 [1,7,3,0,6,0,4,5,0,2] [] [] t27284 = true := by
  dsimp only [t27284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53251_ok]
  decide +kernel
def t27283 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27283_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,4,5,0,2] [7] [] t27283 = true := by
  decide +kernel
def t27282 : CertTree := (.dual 8 [(2,p 0x34b14830e1882)] [])
theorem t27282_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,4,7,6,2] [] [] t27282 = true := by
  decide +kernel
def t27281 : CertTree := (.advance 8 10 t53250)
theorem t27281_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,4,0,6,2] [] [] t27281 = true := by
  dsimp only [t27281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53250_ok]
  decide +kernel
def t27280 : CertTree := (.advance 8 10 t53249)
theorem t27280_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,4,0,6,2] [] [] t27280 = true := by
  dsimp only [t27280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53249_ok]
  decide +kernel
def t27279 : CertTree := (.conflictDup 0 2 8 10)
theorem t27279_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,4,0,6,2] [] [] t27279 = true := by
  decide +kernel
def t27278 : CertTree := (.dual 16 [(2,p 0x54a41c420c3cd1483122082),(1,p 0x4a1034910830e1882)] [])
theorem t27278_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,4,0,6,2] [7] [] t27278 = true := by
  decide +kernel
def t27277 : CertTree := (.conflictDup 5 7 8 10)
theorem t27277_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,4,6,7,2] [] [] t27277 = true := by
  decide +kernel
def t27276 : CertTree := (.branch false t53245 [(1,t53246),(3,t53247),(8,t53248)])
theorem t27276_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,4,6,0,2] [] [] t27276 = true := by
  dsimp only [t27276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53245_ok,t53246_ok,t53247_ok,t53248_ok]
  decide +kernel
def t27275 : CertTree := (.conflictDup 2 4 6 8)
theorem t27275_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,4,6,0,2] [] [] t27275 = true := by
  decide +kernel
def t27274 : CertTree := (.conflictDup 1 3 6 8)
theorem t27274_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,4,6,0,2] [] [] t27274 = true := by
  decide +kernel
def t27273 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t27273_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,4,6,0,2] [7] [] t27273 = true := by
  decide +kernel
def t27272 : CertTree := (.conflictDup 5 7 8 10)
theorem t27272_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,4,0,7,2] [] [] t27272 = true := by
  decide +kernel
def t27271 : CertTree := (.conflictDup 4 6 6 8)
theorem t27271_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,4,7,0,2] [] [] t27271 = true := by
  decide +kernel
def t27270 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t27270_ok : checkTreeNode 11 72 8 [1,0,3,7,6,5,4,0,0,2] [] [] t27270 = true := by
  decide +kernel
def t27269 : CertTree := (.conflictDup 0 3 4 6)
theorem t27269_ok : checkTreeNode 11 72 8 [1,7,3,0,6,5,4,0,0,2] [] [] t27269 = true := by
  decide +kernel
def t27268 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27268_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,4,0,0,2] [7] [] t27268 = true := by
  decide +kernel
def t27267 : CertTree := (.advance 8 10 t53244)
theorem t27267_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,4,7,6,2] [] [] t27267 = true := by
  dsimp only [t27267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53244_ok]
  decide +kernel
def t27266 : CertTree := (.advance 8 10 t53243)
theorem t27266_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,4,0,6,2] [] [] t27266 = true := by
  dsimp only [t27266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53243_ok]
  decide +kernel
def t27265 : CertTree := (.advance 8 10 t53242)
theorem t27265_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,4,0,6,2] [] [] t27265 = true := by
  dsimp only [t27265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53242_ok]
  decide +kernel
def t27264 : CertTree := (.conflictDup 0 2 8 10)
theorem t27264_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,4,0,6,2] [] [] t27264 = true := by
  decide +kernel
def t27263 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d1483122082),(1,p 0x4c841c78e628b10830e1882)] [])
theorem t27263_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,4,0,6,2] [7] [] t27263 = true := by
  decide +kernel
def t27262 : CertTree := (.branch false t53238 [(1,t53239),(3,t53240),(5,t53241)])
theorem t27262_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,4,6,7,2] [] [] t27262 = true := by
  dsimp only [t27262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53238_ok,t53239_ok,t53240_ok,t53241_ok]
  decide +kernel
def t27261 : CertTree := (.branch false t53234 [(1,t53235),(3,t53236),(8,t53237)])
theorem t27261_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,4,6,0,2] [] [] t27261 = true := by
  dsimp only [t27261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53234_ok,t53235_ok,t53236_ok,t53237_ok]
  decide +kernel
def t27260 : CertTree := (.conflictDup 2 4 6 8)
theorem t27260_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,4,6,0,2] [] [] t27260 = true := by
  decide +kernel
def t27259 : CertTree := (.conflictDup 1 3 6 8)
theorem t27259_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,4,6,0,2] [] [] t27259 = true := by
  decide +kernel
def t27258 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27258_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,4,6,0,2] [7] [] t27258 = true := by
  decide +kernel
def t27257 : CertTree := (.branch false t53230 [(1,t53231),(3,t53232),(7,t53233)])
theorem t27257_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,4,0,7,2] [] [] t27257 = true := by
  dsimp only [t27257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53230_ok,t53231_ok,t53232_ok,t53233_ok]
  decide +kernel
def t27256 : CertTree := (.conflictDup 4 6 6 8)
theorem t27256_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,4,7,0,2] [] [] t27256 = true := by
  decide +kernel
def t27255 : CertTree := (.conflictDup 2 4 5 7)
theorem t27255_ok : checkTreeNode 11 72 8 [1,0,3,7,5,6,4,0,0,2] [] [] t27255 = true := by
  decide +kernel
def t27254 : CertTree := (.conflictDup 1 3 5 7)
theorem t27254_ok : checkTreeNode 11 72 8 [1,7,3,0,5,6,4,0,0,2] [] [] t27254 = true := by
  decide +kernel
def t27253 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27253_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,4,0,0,2] [7] [] t27253 = true := by
  decide +kernel
def t27252 : CertTree := (.conflictDup 2 4 8 10)
theorem t27252_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,4,0,7,2] [] [] t27252 = true := by
  decide +kernel
def t27251 : CertTree := (.conflictDup 3 5 6 8)
theorem t27251_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,4,7,0,2] [] [] t27251 = true := by
  decide +kernel
def t27250 : CertTree := (.conflictDup 3 5 5 7)
theorem t27250_ok : checkTreeNode 11 72 8 [1,0,3,6,5,7,4,0,0,2] [] [] t27250 = true := by
  decide +kernel
def t27249 : CertTree := (.conflictDup 0 3 3 5)
theorem t27249_ok : checkTreeNode 11 72 8 [1,7,3,6,5,0,4,0,0,2] [] [] t27249 = true := by
  decide +kernel
def t27248 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t27248_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,4,0,0,2] [7] [] t27248 = true := by
  decide +kernel
def t27247 : CertTree := (.branch false t53225 [(3,t53226),(5,t53227),(7,t53228),(8,t53229)])
theorem t27247_ok : checkTreeNode 11 72 8 [1,6,3,0,5,0,4,0,0,2] [] [] t27247 = true := by
  dsimp only [t27247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53225_ok,t53226_ok,t53227_ok,t53228_ok,t53229_ok]
  decide +kernel
def t27246 : CertTree := (.advance 2 4 t53224)
theorem t27246_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,4,6,7,2] [] [] t27246 = true := by
  dsimp only [t27246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53224_ok]
  decide +kernel
def t27245 : CertTree := (.advance 2 4 t53223)
theorem t27245_ok : checkTreeNode 11 72 8 [1,0,3,5,0,7,4,6,0,2] [] [] t27245 = true := by
  dsimp only [t27245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53223_ok]
  decide +kernel
def t27244 : CertTree := (.advance 2 4 t53222)
theorem t27244_ok : checkTreeNode 11 72 8 [1,0,3,5,7,0,4,6,0,2] [] [] t27244 = true := by
  dsimp only [t27244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53222_ok]
  decide +kernel
def t27243 : CertTree := (.conflictDup 1 3 6 8)
theorem t27243_ok : checkTreeNode 11 72 8 [1,7,3,5,0,0,4,6,0,2] [] [] t27243 = true := by
  decide +kernel
def t27242 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t27242_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,4,6,0,2] [7] [] t27242 = true := by
  decide +kernel
def t27241 : CertTree := (.advance 2 4 t53221)
theorem t27241_ok : checkTreeNode 11 72 8 [1,0,3,5,0,6,4,0,7,2] [] [] t27241 = true := by
  dsimp only [t27241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53221_ok]
  decide +kernel
def t27240 : CertTree := (.advance 2 4 t53220)
theorem t27240_ok : checkTreeNode 11 72 8 [1,0,3,5,0,6,4,7,0,2] [] [] t27240 = true := by
  dsimp only [t27240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53220_ok]
  decide +kernel
def t27239 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t27239_ok : checkTreeNode 11 72 8 [1,0,3,5,7,6,4,0,0,2] [] [] t27239 = true := by
  decide +kernel
def t27238 : CertTree := (.conflictDup 1 3 5 7)
theorem t27238_ok : checkTreeNode 11 72 8 [1,7,3,5,0,6,4,0,0,2] [] [] t27238 = true := by
  decide +kernel
def t27237 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t27237_ok : checkTreeNode 11 72 8 [1,0,3,5,0,6,4,0,0,2] [7] [] t27237 = true := by
  decide +kernel
def t27236 : CertTree := (.advance 2 4 t53219)
theorem t27236_ok : checkTreeNode 11 72 8 [1,0,3,5,6,0,4,0,7,2] [] [] t27236 = true := by
  dsimp only [t27236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53219_ok]
  decide +kernel
def t27235 : CertTree := (.conflictDup 3 5 6 8)
theorem t27235_ok : checkTreeNode 11 72 8 [1,0,3,5,6,0,4,7,0,2] [] [] t27235 = true := by
  decide +kernel
def t27234 : CertTree := (.conflictDup 3 5 5 7)
theorem t27234_ok : checkTreeNode 11 72 8 [1,0,3,5,6,7,4,0,0,2] [] [] t27234 = true := by
  decide +kernel
def t27233 : CertTree := (.conflictDup 0 3 3 5)
theorem t27233_ok : checkTreeNode 11 72 8 [1,7,3,5,6,0,4,0,0,2] [] [] t27233 = true := by
  decide +kernel
def t27232 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t27232_ok : checkTreeNode 11 72 8 [1,0,3,5,6,0,4,0,0,2] [7] [] t27232 = true := by
  decide +kernel
def t27231 : CertTree := (.conflictDup 0 3 8 10)
theorem t27231_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,4,0,7,2] [] [] t27231 = true := by
  decide +kernel
def t27230 : CertTree := (.advance 1 3 t53218)
theorem t27230_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,4,7,0,2] [] [] t27230 = true := by
  dsimp only [t27230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53218_ok]
  decide +kernel
def t27229 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t27229_ok : checkTreeNode 11 72 8 [1,5,3,0,0,7,4,0,0,2] [] [] t27229 = true := by
  decide +kernel
def t27228 : CertTree := (.advance 1 3 t53217)
theorem t27228_ok : checkTreeNode 11 72 8 [1,5,3,0,7,0,4,0,0,2] [] [] t27228 = true := by
  dsimp only [t27228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53217_ok]
  decide +kernel
def t27227 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t27227_ok : checkTreeNode 11 72 8 [1,5,3,7,0,0,4,0,0,2] [] [] t27227 = true := by
  decide +kernel
def t27226 : CertTree := (.dual 16 [(2,p 0xaaa520e44f2c520c2904),(1,p 0xaa2420e3cf24420c2104),(1,p 0xa4a47962108)] [])
theorem t27226_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,4,0,0,2] [7] [] t27226 = true := by
  decide +kernel
def t11225 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t11225_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,4,5,6,2] [] [] t11225 = true := by
  decide +kernel
def t11224 : CertTree := (.branch false t27288 [(1,t27289),(3,t27290),(4,t27291),(8,t27292)])
theorem t11224_ok : checkTreeNode 11 72 7 [1,0,3,0,0,6,4,5,0,2] [] [] t11224 = true := by
  dsimp only [t11224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27288_ok,t27289_ok,t27290_ok,t27291_ok,t27292_ok]
  decide +kernel
def t11223 : CertTree := (.branch false t27283 [(1,t27284),(3,t27285),(5,t27286),(8,t27287)])
theorem t11223_ok : checkTreeNode 11 72 7 [1,0,3,0,6,0,4,5,0,2] [] [] t11223 = true := by
  dsimp only [t11223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27283_ok,t27284_ok,t27285_ok,t27286_ok,t27287_ok]
  decide +kernel
def t11222 : CertTree := (.conflictDup 2 4 6 8)
theorem t11222_ok : checkTreeNode 11 72 7 [1,0,3,6,0,0,4,5,0,2] [] [] t11222 = true := by
  decide +kernel
def t11221 : CertTree := (.conflictDup 1 3 6 8)
theorem t11221_ok : checkTreeNode 11 72 7 [1,6,3,0,0,0,4,5,0,2] [] [] t11221 = true := by
  decide +kernel
def t11220 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t11220_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,4,5,0,2] [6] [] t11220 = true := by
  decide +kernel
def t11219 : CertTree := (.branch false t27278 [(1,t27279),(3,t27280),(4,t27281),(7,t27282)])
theorem t11219_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,4,0,6,2] [] [] t11219 = true := by
  dsimp only [t11219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27278_ok,t27279_ok,t27280_ok,t27281_ok,t27282_ok]
  decide +kernel
def t11218 : CertTree := (.branch false t27273 [(1,t27274),(3,t27275),(4,t27276),(8,t27277)])
theorem t11218_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,4,6,0,2] [] [] t11218 = true := by
  dsimp only [t11218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27273_ok,t27274_ok,t27275_ok,t27276_ok,t27277_ok]
  decide +kernel
def t11217 : CertTree := (.branch false t27268 [(1,t27269),(3,t27270),(7,t27271),(8,t27272)])
theorem t11217_ok : checkTreeNode 11 72 7 [1,0,3,0,6,5,4,0,0,2] [] [] t11217 = true := by
  dsimp only [t11217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27268_ok,t27269_ok,t27270_ok,t27271_ok,t27272_ok]
  decide +kernel
def t11216 : CertTree := (.conflictDup 2 4 5 7)
theorem t11216_ok : checkTreeNode 11 72 7 [1,0,3,6,0,5,4,0,0,2] [] [] t11216 = true := by
  decide +kernel
def t11215 : CertTree := (.conflictDup 1 3 5 7)
theorem t11215_ok : checkTreeNode 11 72 7 [1,6,3,0,0,5,4,0,0,2] [] [] t11215 = true := by
  decide +kernel
def t11214 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c831a2082),(1111,p 0x154c841c420c3c91083121882)] [])
theorem t11214_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,4,0,0,2] [6] [] t11214 = true := by
  decide +kernel
def t11213 : CertTree := (.branch false t27263 [(1,t27264),(3,t27265),(5,t27266),(7,t27267)])
theorem t11213_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,4,0,6,2] [] [] t11213 = true := by
  dsimp only [t11213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27263_ok,t27264_ok,t27265_ok,t27266_ok,t27267_ok]
  decide +kernel
def t11212 : CertTree := (.branch false t27258 [(1,t27259),(3,t27260),(5,t27261),(8,t27262)])
theorem t11212_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,4,6,0,2] [] [] t11212 = true := by
  dsimp only [t11212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27258_ok,t27259_ok,t27260_ok,t27261_ok,t27262_ok]
  decide +kernel
def t11211 : CertTree := (.branch false t27253 [(1,t27254),(3,t27255),(7,t27256),(8,t27257)])
theorem t11211_ok : checkTreeNode 11 72 7 [1,0,3,0,5,6,4,0,0,2] [] [] t11211 = true := by
  dsimp only [t11211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27253_ok,t27254_ok,t27255_ok,t27256_ok,t27257_ok]
  decide +kernel
def t11210 : CertTree := (.branch false t27248 [(1,t27249),(5,t27250),(7,t27251),(8,t27252)])
theorem t11210_ok : checkTreeNode 11 72 7 [1,0,3,6,5,0,4,0,0,2] [] [] t11210 = true := by
  dsimp only [t11210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27248_ok,t27249_ok,t27250_ok,t27251_ok,t27252_ok]
  decide +kernel
def t11209 : CertTree := (.advance 0 2 t27247)
theorem t11209_ok : checkTreeNode 11 72 7 [1,6,3,0,5,0,4,0,0,2] [] [] t11209 = true := by
  dsimp only [t11209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27247_ok]
  decide +kernel
def t11208 : CertTree := (.dual 5001 [(682,p 0x1554a41c88e628d1483122082),(227,p 0x1521081e398a10840e1882)] [])
theorem t11208_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,4,0,0,2] [6] [] t11208 = true := by
  decide +kernel
def t11207 : CertTree := (.conflictDup 2 4 8 10)
theorem t11207_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,4,0,6,2] [] [] t11207 = true := by
  decide +kernel
def t11206 : CertTree := (.branch false t27242 [(1,t27243),(4,t27244),(5,t27245),(8,t27246)])
theorem t11206_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,4,6,0,2] [] [] t11206 = true := by
  dsimp only [t11206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27242_ok,t27243_ok,t27244_ok,t27245_ok,t27246_ok]
  decide +kernel
def t11205 : CertTree := (.branch false t27237 [(1,t27238),(4,t27239),(7,t27240),(8,t27241)])
theorem t11205_ok : checkTreeNode 11 72 7 [1,0,3,5,0,6,4,0,0,2] [] [] t11205 = true := by
  dsimp only [t11205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27237_ok,t27238_ok,t27239_ok,t27240_ok,t27241_ok]
  decide +kernel
def t11204 : CertTree := (.branch false t27232 [(1,t27233),(5,t27234),(7,t27235),(8,t27236)])
theorem t11204_ok : checkTreeNode 11 72 7 [1,0,3,5,6,0,4,0,0,2] [] [] t11204 = true := by
  dsimp only [t11204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27232_ok,t27233_ok,t27234_ok,t27235_ok,t27236_ok]
  decide +kernel
def t11203 : CertTree := (.dual 10 [(1,p 0x2aa9483913c62902946),(1,p 0x1544841c79a2948),(1,p 0x1521081a294a)] [])
theorem t11203_ok : checkTreeNode 11 72 7 [1,6,3,5,0,0,4,0,0,2] [] [] t11203 = true := by
  decide +kernel
def t11202 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11202_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,4,0,0,2] [6] [] t11202 = true := by
  decide +kernel
def t11201 : CertTree := (.branch false t27226 [(3,t27227),(4,t27228),(5,t27229),(7,t27230),(8,t27231)])
theorem t11201_ok : checkTreeNode 11 72 7 [1,5,3,0,0,0,4,0,0,2] [] [] t11201 = true := by
  dsimp only [t11201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27226_ok,t27227_ok,t27228_ok,t27229_ok,t27230_ok,t27231_ok]
  decide +kernel
def t3565 : CertTree := (.branch false t11220 [(1,t11221),(3,t11222),(4,t11223),(5,t11224),(8,t11225)])
theorem t3565_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,4,5,0,2] [] [] t3565 = true := by
  dsimp only [t3565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11220_ok,t11221_ok,t11222_ok,t11223_ok,t11224_ok,t11225_ok]
  decide +kernel
def t3564 : CertTree := (.branch false t11214 [(1,t11215),(3,t11216),(4,t11217),(7,t11218),(8,t11219)])
theorem t3564_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,4,0,0,2] [] [] t3564 = true := by
  dsimp only [t3564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11214_ok,t11215_ok,t11216_ok,t11217_ok,t11218_ok,t11219_ok]
  decide +kernel
def t3563 : CertTree := (.branch false t11208 [(1,t11209),(3,t11210),(5,t11211),(7,t11212),(8,t11213)])
theorem t3563_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,4,0,0,2] [] [] t3563 = true := by
  dsimp only [t3563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11208_ok,t11209_ok,t11210_ok,t11211_ok,t11212_ok,t11213_ok]
  decide +kernel
def t3562 : CertTree := (.branch false t11202 [(1,t11203),(4,t11204),(5,t11205),(7,t11206),(8,t11207)])
theorem t3562_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,4,0,0,2] [] [] t3562 = true := by
  dsimp only [t3562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11202_ok,t11203_ok,t11204_ok,t11205_ok,t11206_ok,t11207_ok]
  decide +kernel
def t3561 : CertTree := (.advance 0 2 t11201)
theorem t3561_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,4,0,0,2] [] [] t3561 = true := by
  dsimp only [t3561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11201_ok]
  decide +kernel
end Pure11L72
