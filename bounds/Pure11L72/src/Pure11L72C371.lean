import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228444 : CertTree := (.conflictDup 3 6 7 9)
theorem t228444_ok : checkTreeNode 11 72 16 [5,7,0,8,1,10,3,15,4,2] [] [] t228444 = true := by
  decide +kernel
def t228443 : CertTree := (.conflictDup 1 3 3 7)
theorem t228443_ok : checkTreeNode 11 72 16 [5,7,15,8,1,10,3,0,4,2] [] [] t228443 = true := by
  decide +kernel
def t228442 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t228442_ok : checkTreeNode 11 72 16 [5,7,0,8,1,10,3,0,4,2] [15] [] t228442 = true := by
  decide +kernel
def t225747 : CertTree := (.branch false t228442 [(2,t228443),(7,t228444)])
theorem t225747_ok : checkTreeNode 11 72 15 [5,7,0,8,1,10,3,0,4,2] [] [] t225747 = true := by
  dsimp only [t225747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228442_ok,t228443_ok,t228444_ok]
  decide +kernel
def t220187 : CertTree := (.advance 4 7 t225747)
theorem t220187_ok : checkTreeNode 11 72 14 [5,7,0,8,1,10,3,0,4,2] [] [] t220187 = true := by
  dsimp only [t220187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225747_ok]
  decide +kernel
def t207382 : CertTree := (.advance 5 7 t220187)
theorem t207382_ok : checkTreeNode 11 72 13 [5,7,0,8,1,10,3,0,4,2] [] [] t207382 = true := by
  dsimp only [t207382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220187_ok]
  decide +kernel
def t182957 : CertTree := (.conflictDup 5 7 7 9)
theorem t182957_ok : checkTreeNode 11 72 12 [7,5,0,8,1,11,3,10,4,2] [] [] t182957 = true := by
  decide +kernel
def t182956 : CertTree := (.conflictDup 1 3 7 10)
theorem t182956_ok : checkTreeNode 11 72 12 [7,5,11,8,1,0,3,10,4,2] [] [] t182956 = true := by
  decide +kernel
def t182955 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182955_ok : checkTreeNode 11 72 12 [7,5,0,8,1,0,3,10,4,2] [11] [] t182955 = true := by
  decide +kernel
def t182954 : CertTree := (.conflictDup 2 5 7 10)
theorem t182954_ok : checkTreeNode 11 72 12 [5,10,9,7,1,0,3,11,4,2] [] [] t182954 = true := by
  decide +kernel
def t182953 : CertTree := (.conflictDup 0 2 4 7)
theorem t182953_ok : checkTreeNode 11 72 12 [5,10,9,7,1,11,3,0,4,2] [] [] t182953 = true := by
  decide +kernel
def t182952 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182952_ok : checkTreeNode 11 72 12 [5,10,9,7,1,0,3,0,4,2] [11] [] t182952 = true := by
  decide +kernel
def t182951 : CertTree := (.conflictDup 2 4 7 10)
theorem t182951_ok : checkTreeNode 11 72 12 [5,9,10,7,1,0,3,11,4,2] [] [] t182951 = true := by
  decide +kernel
def t182950 : CertTree := (.conflictDup 0 2 5 7)
theorem t182950_ok : checkTreeNode 11 72 12 [5,9,10,7,1,11,3,0,4,2] [] [] t182950 = true := by
  decide +kernel
def t182949 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182949_ok : checkTreeNode 11 72 12 [5,9,10,7,1,0,3,0,4,2] [11] [] t182949 = true := by
  decide +kernel
def t182948 : CertTree := (.conflictDup 2 5 7 10)
theorem t182948_ok : checkTreeNode 11 72 12 [5,8,7,9,1,0,3,11,4,2] [] [] t182948 = true := by
  decide +kernel
def t182947 : CertTree := (.conflictDup 1 3 4 7)
theorem t182947_ok : checkTreeNode 11 72 12 [5,8,7,9,1,11,3,0,4,2] [] [] t182947 = true := by
  decide +kernel
def t182946 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182946_ok : checkTreeNode 11 72 12 [5,8,7,9,1,0,3,0,4,2] [11] [] t182946 = true := by
  decide +kernel
def t182945 : CertTree := (.conflictDup 5 7 7 9)
theorem t182945_ok : checkTreeNode 11 72 12 [5,7,0,8,1,11,3,10,4,2] [] [] t182945 = true := by
  decide +kernel
def t182944 : CertTree := (.conflictDup 2 4 6 10)
theorem t182944_ok : checkTreeNode 11 72 12 [5,7,11,8,1,0,3,10,4,2] [] [] t182944 = true := by
  decide +kernel
def t182943 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182943_ok : checkTreeNode 11 72 12 [5,7,0,8,1,0,3,10,4,2] [11] [] t182943 = true := by
  decide +kernel
def t182942 : CertTree := (.advance 0 2 t207382)
theorem t182942_ok : checkTreeNode 11 72 12 [5,7,0,8,1,10,3,0,4,2] [] [] t182942 = true := by
  dsimp only [t182942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207382_ok]
  decide +kernel
def t182941 : CertTree := (.conflictDup 1 3 7 10)
theorem t182941_ok : checkTreeNode 11 72 12 [5,7,10,8,1,0,3,11,4,2] [] [] t182941 = true := by
  decide +kernel
def t182940 : CertTree := (.conflictDup 0 2 4 6)
theorem t182940_ok : checkTreeNode 11 72 12 [5,7,10,8,1,11,3,0,4,2] [] [] t182940 = true := by
  decide +kernel
def t182939 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182939_ok : checkTreeNode 11 72 12 [5,7,10,8,1,0,3,0,4,2] [11] [] t182939 = true := by
  decide +kernel
def t182938 : CertTree := (.conflictDup 2 4 7 10)
theorem t182938_ok : checkTreeNode 11 72 12 [5,7,8,9,1,0,3,11,4,2] [] [] t182938 = true := by
  decide +kernel
def t182937 : CertTree := (.conflictDup 1 3 4 7)
theorem t182937_ok : checkTreeNode 11 72 12 [5,7,8,9,1,11,3,0,4,2] [] [] t182937 = true := by
  decide +kernel
def t182936 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182936_ok : checkTreeNode 11 72 12 [5,7,8,9,1,0,3,0,4,2] [11] [] t182936 = true := by
  decide +kernel
def t150052 : CertTree := (.branch false t182955 [(2,t182956),(5,t182957)])
theorem t150052_ok : checkTreeNode 11 72 11 [7,5,0,8,1,0,3,10,4,2] [] [] t150052 = true := by
  dsimp only [t150052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182955_ok,t182956_ok,t182957_ok]
  decide +kernel
def t150051 : CertTree := (.dual 9997 [(714,p 0x15290714830a4144a083c618830c2),(715,p 0x18c6)] [])
theorem t150051_ok : checkTreeNode 11 72 11 [7,5,0,8,1,10,3,0,4,2] [] [] t150051 = true := by
  decide +kernel
def t150050 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t150050_ok : checkTreeNode 11 72 11 [7,5,10,8,1,0,3,0,4,2] [] [] t150050 = true := by
  decide +kernel
def t150049 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t150049_ok : checkTreeNode 11 72 11 [7,5,0,8,1,0,3,0,4,2] [10] [] t150049 = true := by
  decide +kernel
def t150048 : CertTree := (.conflictDup 2 4 7 10)
theorem t150048_ok : checkTreeNode 11 72 11 [5,0,9,7,1,0,3,10,4,2] [] [] t150048 = true := by
  decide +kernel
def t150047 : CertTree := (.dual 9996 [(714,p 0xa94838a418520a25041a3082),(715,p 0x1084)] [])
theorem t150047_ok : checkTreeNode 11 72 11 [5,0,9,7,1,10,3,0,4,2] [] [] t150047 = true := by
  decide +kernel
def t150046 : CertTree := (.branch false t182952 [(5,t182953),(7,t182954)])
theorem t150046_ok : checkTreeNode 11 72 11 [5,10,9,7,1,0,3,0,4,2] [] [] t150046 = true := by
  dsimp only [t150046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182952_ok,t182953_ok,t182954_ok]
  decide +kernel
def t150045 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150045_ok : checkTreeNode 11 72 11 [5,0,9,7,1,0,3,0,4,2] [10] [] t150045 = true := by
  decide +kernel
def t150044 : CertTree := (.conflictDup 0 2 7 9)
theorem t150044_ok : checkTreeNode 11 72 11 [5,9,0,7,1,0,3,10,4,2] [] [] t150044 = true := by
  decide +kernel
def t150043 : CertTree := (.conflictDup 0 2 4 7)
theorem t150043_ok : checkTreeNode 11 72 11 [5,9,0,7,1,10,3,0,4,2] [] [] t150043 = true := by
  decide +kernel
def t150042 : CertTree := (.branch false t182949 [(5,t182950),(7,t182951)])
theorem t150042_ok : checkTreeNode 11 72 11 [5,9,10,7,1,0,3,0,4,2] [] [] t150042 = true := by
  dsimp only [t150042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182949_ok,t182950_ok,t182951_ok]
  decide +kernel
def t150041 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t150041_ok : checkTreeNode 11 72 11 [5,9,0,7,1,0,3,0,4,2] [10] [] t150041 = true := by
  decide +kernel
def t150040 : CertTree := (.conflictDup 2 5 7 10)
theorem t150040_ok : checkTreeNode 11 72 11 [5,0,7,8,1,0,3,10,4,2] [] [] t150040 = true := by
  decide +kernel
def t150039 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t150039_ok : checkTreeNode 11 72 11 [5,0,7,8,1,10,3,0,4,2] [] [] t150039 = true := by
  decide +kernel
def t150038 : CertTree := (.conflictDup 0 2 2 4)
theorem t150038_ok : checkTreeNode 11 72 11 [5,10,7,8,1,0,3,0,4,2] [] [] t150038 = true := by
  decide +kernel
def t150037 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150037_ok : checkTreeNode 11 72 11 [5,0,7,8,1,0,3,0,4,2] [10] [] t150037 = true := by
  decide +kernel
def t150036 : CertTree := (.branch false t182946 [(5,t182947),(7,t182948)])
theorem t150036_ok : checkTreeNode 11 72 11 [5,8,7,9,1,0,3,0,4,2] [] [] t150036 = true := by
  dsimp only [t150036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182946_ok,t182947_ok,t182948_ok]
  decide +kernel
def t150035 : CertTree := (.branch false t182943 [(2,t182944),(5,t182945)])
theorem t150035_ok : checkTreeNode 11 72 11 [5,7,0,8,1,0,3,10,4,2] [] [] t150035 = true := by
  dsimp only [t150035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182943_ok,t182944_ok,t182945_ok]
  decide +kernel
def t150034 : CertTree := (.advance 4 6 t182942)
theorem t150034_ok : checkTreeNode 11 72 11 [5,7,0,8,1,10,3,0,4,2] [] [] t150034 = true := by
  dsimp only [t150034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182942_ok]
  decide +kernel
def t150033 : CertTree := (.branch false t182939 [(5,t182940),(7,t182941)])
theorem t150033_ok : checkTreeNode 11 72 11 [5,7,10,8,1,0,3,0,4,2] [] [] t150033 = true := by
  dsimp only [t150033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182939_ok,t182940_ok,t182941_ok]
  decide +kernel
def t150032 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t150032_ok : checkTreeNode 11 72 11 [5,7,0,8,1,0,3,0,4,2] [10] [] t150032 = true := by
  decide +kernel
def t150031 : CertTree := (.branch false t182936 [(5,t182937),(7,t182938)])
theorem t150031_ok : checkTreeNode 11 72 11 [5,7,8,9,1,0,3,0,4,2] [] [] t150031 = true := by
  dsimp only [t150031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182936_ok,t182937_ok,t182938_ok]
  decide +kernel
def t110846 : CertTree := (.conflictDup 0 2 7 10)
theorem t110846_ok : checkTreeNode 11 72 10 [7,8,5,0,1,0,3,9,4,2] [] [] t110846 = true := by
  decide +kernel
def t110845 : CertTree := (.conflictDup 1 3 4 7)
theorem t110845_ok : checkTreeNode 11 72 10 [7,8,5,0,1,9,3,0,4,2] [] [] t110845 = true := by
  decide +kernel
def t110844 : CertTree := (.conflictDup 0 2 2 5)
theorem t110844_ok : checkTreeNode 11 72 10 [7,8,5,9,1,0,3,0,4,2] [] [] t110844 = true := by
  decide +kernel
def t110843 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110843_ok : checkTreeNode 11 72 10 [7,8,5,0,1,0,3,0,4,2] [9] [] t110843 = true := by
  decide +kernel
def t110842 : CertTree := (.conflictDup 0 2 7 9)
theorem t110842_ok : checkTreeNode 11 72 10 [8,5,7,0,1,0,3,9,4,2] [] [] t110842 = true := by
  decide +kernel
def t110841 : CertTree := (.conflictDup 1 3 5 7)
theorem t110841_ok : checkTreeNode 11 72 10 [8,5,7,0,1,9,3,0,4,2] [] [] t110841 = true := by
  decide +kernel
def t110840 : CertTree := (.dual 9997 [(161,p 0xa94839528c512620630c3184),(1129,p 0x2a520e3c73143988),(323,p 0x29081a318a)] [])
theorem t110840_ok : checkTreeNode 11 72 10 [8,5,7,9,1,0,3,0,4,2] [] [] t110840 = true := by
  decide +kernel
def t110839 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110839_ok : checkTreeNode 11 72 10 [8,5,7,0,1,0,3,0,4,2] [9] [] t110839 = true := by
  decide +kernel
def t110838 : CertTree := (.branch false t150049 [(2,t150050),(5,t150051),(7,t150052)])
theorem t110838_ok : checkTreeNode 11 72 10 [7,5,0,8,1,0,3,0,4,2] [] [] t110838 = true := by
  dsimp only [t110838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150049_ok,t150050_ok,t150051_ok,t150052_ok]
  decide +kernel
def t110837 : CertTree := (.conflictDup 1 3 7 9)
theorem t110837_ok : checkTreeNode 11 72 10 [7,5,8,0,1,0,3,9,4,2] [] [] t110837 = true := by
  decide +kernel
def t110836 : CertTree := (.conflictDup 0 2 5 7)
theorem t110836_ok : checkTreeNode 11 72 10 [7,5,8,0,1,9,3,0,4,2] [] [] t110836 = true := by
  decide +kernel
def t110835 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t110835_ok : checkTreeNode 11 72 10 [7,5,8,9,1,0,3,0,4,2] [] [] t110835 = true := by
  decide +kernel
def t110834 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110834_ok : checkTreeNode 11 72 10 [7,5,8,0,1,0,3,0,4,2] [9] [] t110834 = true := by
  decide +kernel
def t110833 : CertTree := (.dual 4 [(1,p 0x3c731458e1082)] [])
theorem t110833_ok : checkTreeNode 11 72 10 [5,0,0,7,1,0,3,9,4,2] [] [] t110833 = true := by
  decide +kernel
def t110832 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t110832_ok : checkTreeNode 11 72 10 [5,0,0,7,1,9,3,0,4,2] [] [] t110832 = true := by
  decide +kernel
def t110831 : CertTree := (.branch false t150045 [(1,t150046),(5,t150047),(7,t150048)])
theorem t110831_ok : checkTreeNode 11 72 10 [5,0,9,7,1,0,3,0,4,2] [] [] t110831 = true := by
  dsimp only [t110831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150045_ok,t150046_ok,t150047_ok,t150048_ok]
  decide +kernel
def t110830 : CertTree := (.branch false t150041 [(2,t150042),(5,t150043),(7,t150044)])
theorem t110830_ok : checkTreeNode 11 72 10 [5,9,0,7,1,0,3,0,4,2] [] [] t110830 = true := by
  dsimp only [t110830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150041_ok,t150042_ok,t150043_ok,t150044_ok]
  decide +kernel
def t110829 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t110829_ok : checkTreeNode 11 72 10 [5,0,0,7,1,0,3,0,4,2] [9] [] t110829 = true := by
  decide +kernel
def t110828 : CertTree := (.branch false t150037 [(1,t150038),(5,t150039),(7,t150040)])
theorem t110828_ok : checkTreeNode 11 72 10 [5,0,7,8,1,0,3,0,4,2] [] [] t110828 = true := by
  dsimp only [t110828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150037_ok,t150038_ok,t150039_ok,t150040_ok]
  decide +kernel
def t110827 : CertTree := (.conflictDup 1 3 7 10)
theorem t110827_ok : checkTreeNode 11 72 10 [5,8,7,0,1,0,3,9,4,2] [] [] t110827 = true := by
  decide +kernel
def t110826 : CertTree := (.conflictDup 0 2 4 7)
theorem t110826_ok : checkTreeNode 11 72 10 [5,8,7,0,1,9,3,0,4,2] [] [] t110826 = true := by
  decide +kernel
def t110825 : CertTree := (.advance 3 5 t150036)
theorem t110825_ok : checkTreeNode 11 72 10 [5,8,7,9,1,0,3,0,4,2] [] [] t110825 = true := by
  dsimp only [t110825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150036_ok]
  decide +kernel
def t110824 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110824_ok : checkTreeNode 11 72 10 [5,8,7,0,1,0,3,0,4,2] [9] [] t110824 = true := by
  decide +kernel
def t110823 : CertTree := (.branch false t150032 [(2,t150033),(5,t150034),(7,t150035)])
theorem t110823_ok : checkTreeNode 11 72 10 [5,7,0,8,1,0,3,0,4,2] [] [] t110823 = true := by
  dsimp only [t110823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150032_ok,t150033_ok,t150034_ok,t150035_ok]
  decide +kernel
def t110822 : CertTree := (.conflictDup 1 3 7 10)
theorem t110822_ok : checkTreeNode 11 72 10 [5,7,8,0,1,0,3,9,4,2] [] [] t110822 = true := by
  decide +kernel
def t110821 : CertTree := (.conflictDup 0 2 5 7)
theorem t110821_ok : checkTreeNode 11 72 10 [5,7,8,0,1,9,3,0,4,2] [] [] t110821 = true := by
  decide +kernel
def t110820 : CertTree := (.advance 3 5 t150031)
theorem t110820_ok : checkTreeNode 11 72 10 [5,7,8,9,1,0,3,0,4,2] [] [] t110820 = true := by
  dsimp only [t110820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150031_ok]
  decide +kernel
def t110819 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110819_ok : checkTreeNode 11 72 10 [5,7,8,0,1,0,3,0,4,2] [9] [] t110819 = true := by
  decide +kernel
def t71152 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71152_ok : checkTreeNode 11 72 9 [7,0,5,0,1,0,3,8,4,2] [] [] t71152 = true := by
  decide +kernel
def t71151 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t71151_ok : checkTreeNode 11 72 9 [7,0,5,0,1,8,3,0,4,2] [] [] t71151 = true := by
  decide +kernel
def t71150 : CertTree := (.dual 6 [(1,p 0x2a520e3c7314318818c3161882)] [])
theorem t71150_ok : checkTreeNode 11 72 9 [7,0,5,8,1,0,3,0,4,2] [] [] t71150 = true := by
  decide +kernel
def t71149 : CertTree := (.branch false t110843 [(3,t110844),(5,t110845),(7,t110846)])
theorem t71149_ok : checkTreeNode 11 72 9 [7,8,5,0,1,0,3,0,4,2] [] [] t71149 = true := by
  dsimp only [t71149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110843_ok,t110844_ok,t110845_ok,t110846_ok]
  decide +kernel
def t71148 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71148_ok : checkTreeNode 11 72 9 [7,0,5,0,1,0,3,0,4,2] [8] [] t71148 = true := by
  decide +kernel
def t71147 : CertTree := (.conflictDup 1 3 7 9)
theorem t71147_ok : checkTreeNode 11 72 9 [0,5,7,0,1,0,3,8,4,2] [] [] t71147 = true := by
  decide +kernel
def t71146 : CertTree := (.conflictDup 1 3 4 7)
theorem t71146_ok : checkTreeNode 11 72 9 [0,5,7,0,1,8,3,0,4,2] [] [] t71146 = true := by
  decide +kernel
def t71145 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t71145_ok : checkTreeNode 11 72 9 [0,5,7,8,1,0,3,0,4,2] [] [] t71145 = true := by
  decide +kernel
def t71144 : CertTree := (.branch false t110839 [(3,t110840),(5,t110841),(7,t110842)])
theorem t71144_ok : checkTreeNode 11 72 9 [8,5,7,0,1,0,3,0,4,2] [] [] t71144 = true := by
  dsimp only [t71144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110839_ok,t110840_ok,t110841_ok,t110842_ok]
  decide +kernel
def t71143 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t71143_ok : checkTreeNode 11 72 9 [0,5,7,0,1,0,3,0,4,2] [8] [] t71143 = true := by
  decide +kernel
def t71142 : CertTree := (.conflictDup 0 2 7 9)
theorem t71142_ok : checkTreeNode 11 72 9 [7,5,0,0,1,0,3,8,4,2] [] [] t71142 = true := by
  decide +kernel
def t71141 : CertTree := (.conflictDup 0 2 4 7)
theorem t71141_ok : checkTreeNode 11 72 9 [7,5,0,0,1,8,3,0,4,2] [] [] t71141 = true := by
  decide +kernel
def t71140 : CertTree := (.advance 3 5 t110838)
theorem t71140_ok : checkTreeNode 11 72 9 [7,5,0,8,1,0,3,0,4,2] [] [] t71140 = true := by
  dsimp only [t71140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110838_ok]
  decide +kernel
def t71139 : CertTree := (.branch false t110834 [(3,t110835),(5,t110836),(7,t110837)])
theorem t71139_ok : checkTreeNode 11 72 9 [7,5,8,0,1,0,3,0,4,2] [] [] t71139 = true := by
  dsimp only [t71139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110834_ok,t110835_ok,t110836_ok,t110837_ok]
  decide +kernel
def t71138 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71138_ok : checkTreeNode 11 72 9 [7,5,0,0,1,0,3,0,4,2] [8] [] t71138 = true := by
  decide +kernel
def t71137 : CertTree := (.branch false t110829 [(1,t110830),(2,t110831),(5,t110832),(7,t110833)])
theorem t71137_ok : checkTreeNode 11 72 9 [5,0,0,7,1,0,3,0,4,2] [] [] t71137 = true := by
  dsimp only [t71137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110829_ok,t110830_ok,t110831_ok,t110832_ok,t110833_ok]
  decide +kernel
def t71136 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71136_ok : checkTreeNode 11 72 9 [5,0,7,0,1,0,3,8,4,2] [] [] t71136 = true := by
  decide +kernel
def t71135 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t71135_ok : checkTreeNode 11 72 9 [5,0,7,0,1,8,3,0,4,2] [] [] t71135 = true := by
  decide +kernel
def t71134 : CertTree := (.advance 3 5 t110828)
theorem t71134_ok : checkTreeNode 11 72 9 [5,0,7,8,1,0,3,0,4,2] [] [] t71134 = true := by
  dsimp only [t71134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110828_ok]
  decide +kernel
def t71133 : CertTree := (.branch false t110824 [(3,t110825),(5,t110826),(7,t110827)])
theorem t71133_ok : checkTreeNode 11 72 9 [5,8,7,0,1,0,3,0,4,2] [] [] t71133 = true := by
  dsimp only [t71133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110824_ok,t110825_ok,t110826_ok,t110827_ok]
  decide +kernel
def t71132 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71132_ok : checkTreeNode 11 72 9 [5,0,7,0,1,0,3,0,4,2] [8] [] t71132 = true := by
  decide +kernel
def t71131 : CertTree := (.conflictDup 0 2 7 9)
theorem t71131_ok : checkTreeNode 11 72 9 [5,7,0,0,1,0,3,8,4,2] [] [] t71131 = true := by
  decide +kernel
def t71130 : CertTree := (.conflictDup 0 2 4 7)
theorem t71130_ok : checkTreeNode 11 72 9 [5,7,0,0,1,8,3,0,4,2] [] [] t71130 = true := by
  decide +kernel
def t71129 : CertTree := (.advance 3 5 t110823)
theorem t71129_ok : checkTreeNode 11 72 9 [5,7,0,8,1,0,3,0,4,2] [] [] t71129 = true := by
  dsimp only [t71129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110823_ok]
  decide +kernel
def t71128 : CertTree := (.branch false t110819 [(3,t110820),(5,t110821),(7,t110822)])
theorem t71128_ok : checkTreeNode 11 72 9 [5,7,8,0,1,0,3,0,4,2] [] [] t71128 = true := by
  dsimp only [t71128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110819_ok,t110820_ok,t110821_ok,t110822_ok]
  decide +kernel
def t71127 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71127_ok : checkTreeNode 11 72 9 [5,7,0,0,1,0,3,0,4,2] [8] [] t71127 = true := by
  decide +kernel
def t39188 : CertTree := (.dual 4 [(1,p 0xf1cc51629061c7)] [])
theorem t39188_ok : checkTreeNode 11 72 8 [0,0,5,0,1,0,3,7,4,2] [] [] t39188 = true := by
  decide +kernel
def t39187 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t39187_ok : checkTreeNode 11 72 8 [0,0,5,0,1,7,3,0,4,2] [] [] t39187 = true := by
  decide +kernel
def t39186 : CertTree := (.dual 9999 [(667,p 0x2a520e4c731439882c9),(666,p 0x2a520e4473143988249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t39186_ok : checkTreeNode 11 72 8 [0,0,5,7,1,0,3,0,4,2] [] [] t39186 = true := by
  decide +kernel
def t39185 : CertTree := (.dual 10003 [(417,p 0x54a41ca94628f1c830c410b),(416,p 0x54a41c78e628d14830a4107),(417,p 0x2a520e3c731458a4187),(5417,p 0x3)] [])
theorem t39185_ok : checkTreeNode 11 72 8 [0,7,5,0,1,0,3,0,4,2] [] [] t39185 = true := by
  decide +kernel
def t39184 : CertTree := (.branch false t71148 [(1,t71149),(3,t71150),(5,t71151),(7,t71152)])
theorem t39184_ok : checkTreeNode 11 72 8 [7,0,5,0,1,0,3,0,4,2] [] [] t39184 = true := by
  dsimp only [t39184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71148_ok,t71149_ok,t71150_ok,t71151_ok,t71152_ok]
  decide +kernel
def t39183 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t39183_ok : checkTreeNode 11 72 8 [0,0,5,0,1,0,3,0,4,2] [7] [] t39183 = true := by
  decide +kernel
def t39182 : CertTree := (.dual 2 [(1,p 0xd18c5163863105)] [])
theorem t39182_ok : checkTreeNode 11 72 8 [0,5,0,0,1,0,3,7,4,2] [] [] t39182 = true := by
  decide +kernel
def t39181 : CertTree := (.dual 16 [(1,p 0x54a41c520c29051e78e310b),(1,p 0x152107163863107),(8,p 0x3)] [])
theorem t39181_ok : checkTreeNode 11 72 8 [0,5,0,0,1,7,3,0,4,2] [] [] t39181 = true := by
  decide +kernel
def t39180 : CertTree := (.dual 9999 [(196,p 0x54a41ca94628831068a310b),(392,p 0x54a41ca90628731068a310b),(588,p 0x54a41c78e628631058a3107),(5295,p 0x3)] [])
theorem t39180_ok : checkTreeNode 11 72 8 [0,5,0,7,1,0,3,0,4,2] [] [] t39180 = true := by
  decide +kernel
def t39179 : CertTree := (.branch false t71143 [(0,t71144),(3,t71145),(5,t71146),(7,t71147)])
theorem t39179_ok : checkTreeNode 11 72 8 [0,5,7,0,1,0,3,0,4,2] [] [] t39179 = true := by
  dsimp only [t39179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71143_ok,t71144_ok,t71145_ok,t71146_ok,t71147_ok]
  decide +kernel
def t39178 : CertTree := (.branch false t71138 [(2,t71139),(3,t71140),(5,t71141),(7,t71142)])
theorem t39178_ok : checkTreeNode 11 72 8 [7,5,0,0,1,0,3,0,4,2] [] [] t39178 = true := by
  dsimp only [t39178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71138_ok,t71139_ok,t71140_ok,t71141_ok,t71142_ok]
  decide +kernel
def t39177 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t39177_ok : checkTreeNode 11 72 8 [0,5,0,0,1,0,3,0,4,2] [7] [] t39177 = true := by
  decide +kernel
def t39176 : CertTree := (.dual 2 [(1,p 0xd18c51638a1082)] [])
theorem t39176_ok : checkTreeNode 11 72 8 [5,0,0,0,1,0,3,7,4,2] [] [] t39176 = true := by
  decide +kernel
def t39175 : CertTree := (.dual 10000 [(667,p 0x54a41c520c29051e6961882),(166,p 0x54a41c520c29051e58e1882),(1500,p 0x1638a1082),(2334,p 0xe1084)] [])
theorem t39175_ok : checkTreeNode 11 72 8 [5,0,0,0,1,7,3,0,4,2] [] [] t39175 = true := by
  decide +kernel
def t39174 : CertTree := (.advance 3 5 t71137)
theorem t39174_ok : checkTreeNode 11 72 8 [5,0,0,7,1,0,3,0,4,2] [] [] t39174 = true := by
  dsimp only [t39174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71137_ok]
  decide +kernel
def t39173 : CertTree := (.branch false t71132 [(1,t71133),(3,t71134),(5,t71135),(7,t71136)])
theorem t39173_ok : checkTreeNode 11 72 8 [5,0,7,0,1,0,3,0,4,2] [] [] t39173 = true := by
  dsimp only [t39173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71132_ok,t71133_ok,t71134_ok,t71135_ok,t71136_ok]
  decide +kernel
def t39172 : CertTree := (.branch false t71127 [(2,t71128),(3,t71129),(5,t71130),(7,t71131)])
theorem t39172_ok : checkTreeNode 11 72 8 [5,7,0,0,1,0,3,0,4,2] [] [] t39172 = true := by
  dsimp only [t39172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71127_ok,t71128_ok,t71129_ok,t71130_ok,t71131_ok]
  decide +kernel
def t39171 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t39171_ok : checkTreeNode 11 72 8 [5,0,0,0,1,0,3,0,4,2] [7] [] t39171 = true := by
  decide +kernel
def t18903 : CertTree := (.branch false t39183 [(0,t39184),(1,t39185),(3,t39186),(5,t39187),(7,t39188)])
theorem t18903_ok : checkTreeNode 11 72 7 [0,0,5,0,1,0,3,0,4,2] [] [] t18903 = true := by
  dsimp only [t18903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39183_ok,t39184_ok,t39185_ok,t39186_ok,t39187_ok,t39188_ok]
  decide +kernel
def t18902 : CertTree := (.branch false t39177 [(0,t39178),(2,t39179),(3,t39180),(5,t39181),(7,t39182)])
theorem t18902_ok : checkTreeNode 11 72 7 [0,5,0,0,1,0,3,0,4,2] [] [] t18902 = true := by
  dsimp only [t18902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39177_ok,t39178_ok,t39179_ok,t39180_ok,t39181_ok,t39182_ok]
  decide +kernel
def t18901 : CertTree := (.branch false t39171 [(1,t39172),(2,t39173),(3,t39174),(5,t39175),(7,t39176)])
theorem t18901_ok : checkTreeNode 11 72 7 [5,0,0,0,1,0,3,0,4,2] [] [] t18901 = true := by
  dsimp only [t18901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39171_ok,t39172_ok,t39173_ok,t39174_ok,t39175_ok,t39176_ok]
  decide +kernel
def t6893 : CertTree := (.dual 30 [(1,p 0x2a418a3cd2cb),(2,p 0x22398a34b249),(2,p 0x1e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t6893_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,3,5,4,2] [] [] t6893 = true := by
  decide +kernel
def t6892 : CertTree := (.conflictDup 4 6 8 10)
theorem t6892_ok : checkTreeNode 11 72 6 [0,0,0,0,1,5,3,0,4,2] [] [] t6892 = true := by
  decide +kernel
def t6891 : CertTree := (.conflictDup 3 5 8 10)
theorem t6891_ok : checkTreeNode 11 72 6 [0,0,0,5,1,0,3,0,4,2] [] [] t6891 = true := by
  decide +kernel
def t6890 : CertTree := (.advance 8 10 t18903)
theorem t6890_ok : checkTreeNode 11 72 6 [0,0,5,0,1,0,3,0,4,2] [] [] t6890 = true := by
  dsimp only [t6890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18903_ok]
  decide +kernel
def t6889 : CertTree := (.advance 8 10 t18902)
theorem t6889_ok : checkTreeNode 11 72 6 [0,5,0,0,1,0,3,0,4,2] [] [] t6889 = true := by
  dsimp only [t6889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18902_ok]
  decide +kernel
def t6888 : CertTree := (.advance 8 10 t18901)
theorem t6888_ok : checkTreeNode 11 72 6 [5,0,0,0,1,0,3,0,4,2] [] [] t6888 = true := by
  dsimp only [t6888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18901_ok]
  decide +kernel
def t6887 : CertTree := (.dual 30 [(1,p 0x1529072a418a3cd2cb),(2,p 0x15290722398a34b249),(2,p 0x29081e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t6887_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,3,0,4,2] [5] [] t6887 = true := by
  decide +kernel
def t1959 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a3cd2cb),(2,p 0x54a4a0aa2398a34b249),(2,p 0x54a4a079e318a2c71c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t1959_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,0,3,0,2] [4] [] t1959 = true := by
  decide +kernel
def t1958 : CertTree := (.branch false t6887 [(0,t6888),(1,t6889),(2,t6890),(3,t6891),(5,t6892),(7,t6893)])
theorem t1958_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,3,0,4,2] [] [] t1958 = true := by
  dsimp only [t1958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6887_ok,t6888_ok,t6889_ok,t6890_ok,t6891_ok,t6892_ok,t6893_ok]
  decide +kernel
end Pure11L72
