import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198890 : CertTree := (.conflictDup 5 7 7 9)
theorem t198890_ok : checkTreeNode 12 85 14 [2,1,0,9,6,8,10,13,5,7,4] [] [] t198890 = true := by
  decide +kernel
def t198889 : CertTree := (.conflictDup 0 3 8 11)
theorem t198889_ok : checkTreeNode 12 85 14 [2,1,13,9,6,8,10,0,5,7,4] [] [] t198889 = true := by
  decide +kernel
def t198888 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198888_ok : checkTreeNode 12 85 14 [2,1,0,9,6,8,10,0,5,7,4] [13] [] t198888 = true := by
  decide +kernel
def t198887 : CertTree := (.conflictDup 5 7 7 10)
theorem t198887_ok : checkTreeNode 12 85 14 [2,1,0,8,6,13,9,10,5,7,4] [] [] t198887 = true := by
  decide +kernel
def t198886 : CertTree := (.conflictDup 0 3 8 11)
theorem t198886_ok : checkTreeNode 12 85 14 [2,1,13,8,6,0,9,10,5,7,4] [] [] t198886 = true := by
  decide +kernel
def t198885 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198885_ok : checkTreeNode 12 85 14 [2,1,0,8,6,0,9,10,5,7,4] [13] [] t198885 = true := by
  decide +kernel
def t198884 : CertTree := (.conflictDup 4 7 7 10)
theorem t198884_ok : checkTreeNode 12 85 14 [2,1,0,8,6,9,10,13,5,7,4] [] [] t198884 = true := by
  decide +kernel
def t198883 : CertTree := (.conflictDup 0 3 8 11)
theorem t198883_ok : checkTreeNode 12 85 14 [2,1,13,8,6,9,10,0,5,7,4] [] [] t198883 = true := by
  decide +kernel
def t198882 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198882_ok : checkTreeNode 12 85 14 [2,1,0,8,6,9,10,0,5,7,4] [13] [] t198882 = true := by
  decide +kernel
def t180568 : CertTree := (.branch false t198888 [(2,t198889),(7,t198890)])
theorem t180568_ok : checkTreeNode 12 85 13 [2,1,0,9,6,8,10,0,5,7,4] [] [] t180568 = true := by
  dsimp only [t180568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198888_ok,t198889_ok,t198890_ok]
  decide +kernel
def t180567 : CertTree := (.branch false t198885 [(2,t198886),(5,t198887)])
theorem t180567_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,9,10,5,7,4] [] [] t180567 = true := by
  dsimp only [t180567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198885_ok,t198886_ok,t198887_ok]
  decide +kernel
def t180566 : CertTree := (.branch false t198882 [(2,t198883),(7,t198884)])
theorem t180566_ok : checkTreeNode 12 85 13 [2,1,0,8,6,9,10,0,5,7,4] [] [] t180566 = true := by
  dsimp only [t180566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198882_ok,t198883_ok,t198884_ok]
  decide +kernel
def t180565 : CertTree := (.conflictDup 4 6 9 11)
theorem t180565_ok : checkTreeNode 12 85 13 [2,1,8,0,6,10,7,0,5,12,4] [] [] t180565 = true := by
  decide +kernel
def t180564 : CertTree := (.conflictDup 5 7 7 9)
theorem t180564_ok : checkTreeNode 12 85 13 [2,1,8,0,6,10,7,12,5,0,4] [] [] t180564 = true := by
  decide +kernel
def t180563 : CertTree := (.conflictDup 0 4 4 7)
theorem t180563_ok : checkTreeNode 12 85 13 [2,1,8,12,6,10,7,0,5,0,4] [] [] t180563 = true := by
  decide +kernel
def t180562 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t180562_ok : checkTreeNode 12 85 13 [2,1,8,0,6,10,7,0,5,0,4] [12] [] t180562 = true := by
  decide +kernel
def t149188 : CertTree := (.advance 8 10 t180568)
theorem t149188_ok : checkTreeNode 12 85 12 [2,1,0,9,6,8,10,0,5,7,4] [] [] t149188 = true := by
  dsimp only [t149188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180568_ok]
  decide +kernel
def t149187 : CertTree := (.advance 8 10 t180567)
theorem t149187_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,9,10,5,7,4] [] [] t149187 = true := by
  dsimp only [t149187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180567_ok]
  decide +kernel
def t149186 : CertTree := (.advance 8 10 t180566)
theorem t149186_ok : checkTreeNode 12 85 12 [2,1,0,8,6,9,10,0,5,7,4] [] [] t149186 = true := by
  dsimp only [t149186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180566_ok]
  decide +kernel
def t149185 : CertTree := (.conflictDup 5 7 9 11)
theorem t149185_ok : checkTreeNode 12 85 12 [2,1,9,0,6,8,7,0,5,11,4] [] [] t149185 = true := by
  decide +kernel
def t149184 : CertTree := (.dual 5000 [(357,p 0x172d4916a40b51c78c41852082902),(536,p 0x5cb5242908)] [])
theorem t149184_ok : checkTreeNode 12 85 12 [2,1,9,0,6,8,7,11,5,0,4] [] [] t149184 = true := by
  decide +kernel
def t149183 : CertTree := (.conflictDup 1 4 4 7)
theorem t149183_ok : checkTreeNode 12 85 12 [2,1,9,11,6,8,7,0,5,0,4] [] [] t149183 = true := by
  decide +kernel
def t149182 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t149182_ok : checkTreeNode 12 85 12 [2,1,9,0,6,8,7,0,5,0,4] [11] [] t149182 = true := by
  decide +kernel
def t149181 : CertTree := (.branch false t180562 [(3,t180563),(7,t180564),(9,t180565)])
theorem t149181_ok : checkTreeNode 12 85 12 [2,1,8,0,6,10,7,0,5,0,4] [] [] t149181 = true := by
  dsimp only [t149181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180562_ok,t180563_ok,t180564_ok,t180565_ok]
  decide +kernel
def t109966 : CertTree := (.conflictDup 4 6 7 9)
theorem t109966_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,8,10,5,7,4] [] [] t109966 = true := by
  decide +kernel
def t109965 : CertTree := (.conflictDup 3 5 8 11)
theorem t109965_ok : checkTreeNode 12 85 11 [2,1,0,10,6,9,8,0,5,7,4] [] [] t109965 = true := by
  decide +kernel
def t109964 : CertTree := (.conflictDup 1 3 9 11)
theorem t109964_ok : checkTreeNode 12 85 11 [2,1,10,0,6,9,8,0,5,7,4] [] [] t109964 = true := by
  decide +kernel
def t109963 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t109963_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,8,0,5,7,4] [10] [] t109963 = true := by
  decide +kernel
def t109962 : CertTree := (.conflictDup 3 5 7 9)
theorem t109962_ok : checkTreeNode 12 85 11 [2,1,0,9,6,0,8,10,5,7,4] [] [] t109962 = true := by
  decide +kernel
def t109961 : CertTree := (.conflictDup 4 6 8 11)
theorem t109961_ok : checkTreeNode 12 85 11 [2,1,0,9,6,10,8,0,5,7,4] [] [] t109961 = true := by
  decide +kernel
def t109960 : CertTree := (.conflictDup 1 3 9 11)
theorem t109960_ok : checkTreeNode 12 85 11 [2,1,10,9,6,0,8,0,5,7,4] [] [] t109960 = true := by
  decide +kernel
def t109959 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109959_ok : checkTreeNode 12 85 11 [2,1,0,9,6,0,8,0,5,7,4] [10] [] t109959 = true := by
  decide +kernel
def t109958 : CertTree := (.dual 9999 [(667,p 0xf24418820c2),(666,p 0xd24418820c2),(667,p 0xb1c318818c2)] [])
theorem t109958_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,9,10,5,7,4] [] [] t109958 = true := by
  decide +kernel
def t109957 : CertTree := (.conflictDup 3 5 8 11)
theorem t109957_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,9,0,5,7,4] [] [] t109957 = true := by
  decide +kernel
def t109956 : CertTree := (.conflictDup 1 3 9 11)
theorem t109956_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,9,0,5,7,4] [] [] t109956 = true := by
  decide +kernel
def t109955 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t109955_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,9,0,5,7,4] [10] [] t109955 = true := by
  decide +kernel
def t109954 : CertTree := (.conflictDup 3 5 7 9)
theorem t109954_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,10,5,7,4] [] [] t109954 = true := by
  decide +kernel
def t109953 : CertTree := (.advance 9 11 t149188)
theorem t109953_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,10,0,5,7,4] [] [] t109953 = true := by
  dsimp only [t109953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149188_ok]
  decide +kernel
def t109952 : CertTree := (.conflictDup 1 3 9 11)
theorem t109952_ok : checkTreeNode 12 85 11 [2,1,10,9,6,8,0,0,5,7,4] [] [] t109952 = true := by
  decide +kernel
def t109951 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t109951_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,0,5,7,4] [10] [] t109951 = true := by
  decide +kernel
def t109950 : CertTree := (.advance 9 11 t149187)
theorem t109950_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,9,10,5,7,4] [] [] t109950 = true := by
  dsimp only [t109950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149187_ok]
  decide +kernel
def t109949 : CertTree := (.conflictDup 4 6 8 11)
theorem t109949_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,9,0,5,7,4] [] [] t109949 = true := by
  decide +kernel
def t109948 : CertTree := (.conflictDup 1 3 9 11)
theorem t109948_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,9,0,5,7,4] [] [] t109948 = true := by
  decide +kernel
def t109947 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109947_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,9,0,5,7,4] [10] [] t109947 = true := by
  decide +kernel
def t109946 : CertTree := (.conflictDup 4 6 7 9)
theorem t109946_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,10,5,7,4] [] [] t109946 = true := by
  decide +kernel
def t109945 : CertTree := (.advance 9 11 t149186)
theorem t109945_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,10,0,5,7,4] [] [] t109945 = true := by
  dsimp only [t109945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149186_ok]
  decide +kernel
def t109944 : CertTree := (.conflictDup 1 3 9 11)
theorem t109944_ok : checkTreeNode 12 85 11 [2,1,10,8,6,9,0,0,5,7,4] [] [] t109944 = true := by
  decide +kernel
def t109943 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t109943_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,0,5,7,4] [10] [] t109943 = true := by
  decide +kernel
def t109942 : CertTree := (.conflictDup 4 6 9 11)
theorem t109942_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,7,5,10,4] [] [] t109942 = true := by
  decide +kernel
def t109941 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109941_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,10,7,5,0,4] [] [] t109941 = true := by
  decide +kernel
def t109940 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t109940_ok : checkTreeNode 12 85 11 [2,1,10,9,6,8,0,7,5,0,4] [] [] t109940 = true := by
  decide +kernel
def t109939 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109939_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,7,5,0,4] [10] [] t109939 = true := by
  decide +kernel
def t109938 : CertTree := (.conflictDup 3 5 9 11)
theorem t109938_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,7,5,10,4] [] [] t109938 = true := by
  decide +kernel
def t109937 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109937_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,10,7,5,0,4] [] [] t109937 = true := by
  decide +kernel
def t109936 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t109936_ok : checkTreeNode 12 85 11 [2,1,10,8,6,9,0,7,5,0,4] [] [] t109936 = true := by
  decide +kernel
def t109935 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109935_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,7,5,0,4] [10] [] t109935 = true := by
  decide +kernel
def t109934 : CertTree := (.conflictDup 6 8 8 11)
theorem t109934_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,7,10,5,8,4] [] [] t109934 = true := by
  decide +kernel
def t109933 : CertTree := (.conflictDup 3 5 5 7)
theorem t109933_ok : checkTreeNode 12 85 11 [2,1,0,10,6,9,7,0,5,8,4] [] [] t109933 = true := by
  decide +kernel
def t109932 : CertTree := (.conflictDup 0 3 8 10)
theorem t109932_ok : checkTreeNode 12 85 11 [2,1,10,0,6,9,7,0,5,8,4] [] [] t109932 = true := by
  decide +kernel
def t109931 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t109931_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,7,0,5,8,4] [10] [] t109931 = true := by
  decide +kernel
def t109930 : CertTree := (.conflictDup 6 8 8 11)
theorem t109930_ok : checkTreeNode 12 85 11 [2,1,0,9,6,0,7,10,5,8,4] [] [] t109930 = true := by
  decide +kernel
def t109929 : CertTree := (.conflictDup 5 7 8 11)
theorem t109929_ok : checkTreeNode 12 85 11 [2,1,0,9,6,10,7,0,5,8,4] [] [] t109929 = true := by
  decide +kernel
def t109928 : CertTree := (.conflictDup 0 3 8 10)
theorem t109928_ok : checkTreeNode 12 85 11 [2,1,10,9,6,0,7,0,5,8,4] [] [] t109928 = true := by
  decide +kernel
def t109927 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109927_ok : checkTreeNode 12 85 11 [2,1,0,9,6,0,7,0,5,8,4] [10] [] t109927 = true := by
  decide +kernel
def t109926 : CertTree := (.branch false t149182 [(3,t149183),(7,t149184),(9,t149185)])
theorem t109926_ok : checkTreeNode 12 85 11 [2,1,9,0,6,8,7,0,5,0,4] [] [] t109926 = true := by
  dsimp only [t109926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149182_ok,t149183_ok,t149184_ok,t149185_ok]
  decide +kernel
def t109925 : CertTree := (.conflictDup 3 5 9 11)
theorem t109925_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,7,0,5,10,4] [] [] t109925 = true := by
  decide +kernel
def t109924 : CertTree := (.conflictDup 4 6 7 9)
theorem t109924_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,7,10,5,0,4] [] [] t109924 = true := by
  decide +kernel
def t109923 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t109923_ok : checkTreeNode 12 85 11 [2,1,10,8,6,9,7,0,5,0,4] [] [] t109923 = true := by
  decide +kernel
def t109922 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109922_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,7,0,5,0,4] [10] [] t109922 = true := by
  decide +kernel
def t109921 : CertTree := (.dual 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] [])
theorem t109921_ok : checkTreeNode 12 85 11 [2,1,8,0,6,0,7,0,5,10,4] [] [] t109921 = true := by
  decide +kernel
def t109920 : CertTree := (.dual 9 [(1,p 0xb96a48b520528e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t109920_ok : checkTreeNode 12 85 11 [2,1,8,0,6,0,7,10,5,0,4] [] [] t109920 = true := by
  decide +kernel
def t109919 : CertTree := (.advance 0 3 t149181)
theorem t109919_ok : checkTreeNode 12 85 11 [2,1,8,0,6,10,7,0,5,0,4] [] [] t109919 = true := by
  dsimp only [t109919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149181_ok]
  decide +kernel
def t109918 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t109918_ok : checkTreeNode 12 85 11 [2,1,8,10,6,0,7,0,5,0,4] [] [] t109918 = true := by
  decide +kernel
def t109917 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t109917_ok : checkTreeNode 12 85 11 [2,1,8,0,6,0,7,0,5,0,4] [10] [] t109917 = true := by
  decide +kernel
def t109916 : CertTree := (.conflictDup 3 5 9 11)
theorem t109916_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,9,0,5,10,4] [] [] t109916 = true := by
  decide +kernel
def t109915 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109915_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,9,10,5,0,4] [] [] t109915 = true := by
  decide +kernel
def t109914 : CertTree := (.conflictDup 0 3 4 6)
theorem t109914_ok : checkTreeNode 12 85 11 [2,1,10,8,6,7,9,0,5,0,4] [] [] t109914 = true := by
  decide +kernel
def t109913 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109913_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,9,0,5,0,4] [10] [] t109913 = true := by
  decide +kernel
def t109912 : CertTree := (.conflictDup 4 6 8 10)
theorem t109912_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,8,0,5,10,4] [] [] t109912 = true := by
  decide +kernel
def t109911 : CertTree := (.conflictDup 4 6 7 9)
theorem t109911_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,8,10,5,0,4] [] [] t109911 = true := by
  decide +kernel
def t109910 : CertTree := (.conflictDup 2 4 5 7)
theorem t109910_ok : checkTreeNode 12 85 11 [2,1,10,7,6,9,8,0,5,0,4] [] [] t109910 = true := by
  decide +kernel
def t109909 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109909_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,8,0,5,0,4] [10] [] t109909 = true := by
  decide +kernel
def t109908 : CertTree := (.conflictDup 4 6 9 11)
theorem t109908_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,9,0,5,10,4] [] [] t109908 = true := by
  decide +kernel
def t109907 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t109907_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,9,10,5,0,4] [] [] t109907 = true := by
  decide +kernel
def t109906 : CertTree := (.conflictDup 2 4 5 7)
theorem t109906_ok : checkTreeNode 12 85 11 [2,1,10,7,6,8,9,0,5,0,4] [] [] t109906 = true := by
  decide +kernel
def t109905 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109905_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,9,0,5,0,4] [10] [] t109905 = true := by
  decide +kernel
def t72230 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t72230_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,9,5,7,4] [] [] t72230 = true := by
  decide +kernel
def t72229 : CertTree := (.branch false t109963 [(2,t109964),(3,t109965),(7,t109966)])
theorem t72229_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,8,0,5,7,4] [] [] t72229 = true := by
  dsimp only [t72229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109963_ok,t109964_ok,t109965_ok,t109966_ok]
  decide +kernel
def t72228 : CertTree := (.branch false t109959 [(2,t109960),(5,t109961),(7,t109962)])
theorem t72228_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,8,0,5,7,4] [] [] t72228 = true := by
  dsimp only [t72228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109959_ok,t109960_ok,t109961_ok,t109962_ok]
  decide +kernel
def t72227 : CertTree := (.conflictDup 0 3 8 10)
theorem t72227_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,8,0,5,7,4] [] [] t72227 = true := by
  decide +kernel
def t72226 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72226_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,0,5,7,4] [9] [] t72226 = true := by
  decide +kernel
def t72225 : CertTree := (.conflictDup 4 6 7 9)
theorem t72225_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,9,5,7,4] [] [] t72225 = true := by
  decide +kernel
def t72224 : CertTree := (.branch false t109955 [(2,t109956),(3,t109957),(7,t109958)])
theorem t72224_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,9,0,5,7,4] [] [] t72224 = true := by
  dsimp only [t72224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109955_ok,t109956_ok,t109957_ok,t109958_ok]
  decide +kernel
def t72223 : CertTree := (.branch false t109951 [(2,t109952),(6,t109953),(7,t109954)])
theorem t72223_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,0,0,5,7,4] [] [] t72223 = true := by
  dsimp only [t72223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109951_ok,t109952_ok,t109953_ok,t109954_ok]
  decide +kernel
def t72222 : CertTree := (.conflictDup 0 3 8 10)
theorem t72222_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,0,0,5,7,4] [] [] t72222 = true := by
  decide +kernel
def t72221 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72221_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,0,5,7,4] [9] [] t72221 = true := by
  decide +kernel
def t72220 : CertTree := (.conflictDup 3 5 7 9)
theorem t72220_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,9,5,7,4] [] [] t72220 = true := by
  decide +kernel
def t72219 : CertTree := (.branch false t109947 [(2,t109948),(5,t109949),(7,t109950)])
theorem t72219_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,9,0,5,7,4] [] [] t72219 = true := by
  dsimp only [t72219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109947_ok,t109948_ok,t109949_ok,t109950_ok]
  decide +kernel
def t72218 : CertTree := (.branch false t109943 [(2,t109944),(6,t109945),(7,t109946)])
theorem t72218_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,0,0,5,7,4] [] [] t72218 = true := by
  dsimp only [t72218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109943_ok,t109944_ok,t109945_ok,t109946_ok]
  decide +kernel
def t72217 : CertTree := (.conflictDup 0 3 8 10)
theorem t72217_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,0,0,5,7,4] [] [] t72217 = true := by
  decide +kernel
def t72216 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t72216_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,0,5,7,4] [9] [] t72216 = true := by
  decide +kernel
def t72215 : CertTree := (.conflictDup 4 6 8 10)
theorem t72215_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,7,5,9,4] [] [] t72215 = true := by
  decide +kernel
def t72214 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t72214_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,9,7,5,0,4] [] [] t72214 = true := by
  decide +kernel
def t72213 : CertTree := (.branch false t109939 [(2,t109940),(6,t109941),(9,t109942)])
theorem t72213_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,0,7,5,0,4] [] [] t72213 = true := by
  dsimp only [t72213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109939_ok,t109940_ok,t109941_ok,t109942_ok]
  decide +kernel
def t72212 : CertTree := (.conflictDup 0 3 7 9)
theorem t72212_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,0,7,5,0,4] [] [] t72212 = true := by
  decide +kernel
def t72211 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t72211_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,7,5,0,4] [9] [] t72211 = true := by
  decide +kernel
def t72210 : CertTree := (.conflictDup 3 5 8 10)
theorem t72210_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,7,5,9,4] [] [] t72210 = true := by
  decide +kernel
def t72209 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t72209_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,9,7,5,0,4] [] [] t72209 = true := by
  decide +kernel
def t72208 : CertTree := (.branch false t109935 [(2,t109936),(6,t109937),(9,t109938)])
theorem t72208_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,0,7,5,0,4] [] [] t72208 = true := by
  dsimp only [t72208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109935_ok,t109936_ok,t109937_ok,t109938_ok]
  decide +kernel
def t72207 : CertTree := (.conflictDup 0 3 7 9)
theorem t72207_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,0,7,5,0,4] [] [] t72207 = true := by
  decide +kernel
def t72206 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t72206_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,7,5,0,4] [9] [] t72206 = true := by
  decide +kernel
def t72205 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t72205_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,7,9,5,8,4] [] [] t72205 = true := by
  decide +kernel
def t72204 : CertTree := (.branch false t109931 [(2,t109932),(3,t109933),(7,t109934)])
theorem t72204_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,7,0,5,8,4] [] [] t72204 = true := by
  dsimp only [t72204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109931_ok,t109932_ok,t109933_ok,t109934_ok]
  decide +kernel
def t72203 : CertTree := (.branch false t109927 [(2,t109928),(5,t109929),(7,t109930)])
theorem t72203_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,7,0,5,8,4] [] [] t72203 = true := by
  dsimp only [t72203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109927_ok,t109928_ok,t109929_ok,t109930_ok]
  decide +kernel
def t72202 : CertTree := (.conflictDup 0 3 9 11)
theorem t72202_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,7,0,5,8,4] [] [] t72202 = true := by
  decide +kernel
def t72201 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72201_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,7,0,5,8,4] [9] [] t72201 = true := by
  decide +kernel
def t72200 : CertTree := (.conflictDup 4 6 8 10)
theorem t72200_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,7,0,5,9,4] [] [] t72200 = true := by
  decide +kernel
def t72199 : CertTree := (.conflictDup 4 6 7 9)
theorem t72199_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,7,9,5,0,4] [] [] t72199 = true := by
  decide +kernel
def t72198 : CertTree := (.conflictDup 3 5 5 7)
theorem t72198_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,7,0,5,0,4] [] [] t72198 = true := by
  decide +kernel
def t72197 : CertTree := (.advance 1 3 t109926)
theorem t72197_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,7,0,5,0,4] [] [] t72197 = true := by
  dsimp only [t72197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109926_ok]
  decide +kernel
def t72196 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72196_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,7,0,5,0,4] [9] [] t72196 = true := by
  decide +kernel
def t72195 : CertTree := (.conflictDup 3 5 8 10)
theorem t72195_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,7,0,5,9,4] [] [] t72195 = true := by
  decide +kernel
def t72194 : CertTree := (.conflictDup 3 5 7 9)
theorem t72194_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,7,9,5,0,4] [] [] t72194 = true := by
  decide +kernel
def t72193 : CertTree := (.branch false t109922 [(2,t109923),(7,t109924),(9,t109925)])
theorem t72193_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,7,0,5,0,4] [] [] t72193 = true := by
  dsimp only [t72193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109922_ok,t109923_ok,t109924_ok,t109925_ok]
  decide +kernel
def t72192 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72192_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,7,0,5,0,4] [] [] t72192 = true := by
  decide +kernel
def t72191 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72191_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,7,0,5,0,4] [9] [] t72191 = true := by
  decide +kernel
def t72190 : CertTree := (.branch false t109917 [(3,t109918),(5,t109919),(7,t109920),(9,t109921)])
theorem t72190_ok : checkTreeNode 12 85 10 [2,1,8,0,6,0,7,0,5,0,4] [] [] t72190 = true := by
  dsimp only [t72190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109917_ok,t109918_ok,t109919_ok,t109920_ok,t109921_ok]
  decide +kernel
def t72189 : CertTree := (.conflictDup 4 6 9 11)
theorem t72189_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,8,0,5,9,4] [] [] t72189 = true := by
  decide +kernel
def t72188 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t72188_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,8,9,5,0,4] [] [] t72188 = true := by
  decide +kernel
def t72187 : CertTree := (.conflictDup 3 5 5 7)
theorem t72187_ok : checkTreeNode 12 85 10 [2,1,0,9,6,7,8,0,5,0,4] [] [] t72187 = true := by
  decide +kernel
def t72186 : CertTree := (.dual 16 [(1,p 0xb96a497290712830941478c41862083102),(2,p 0xb94a4894202108),(1,p 0xb94a4884202108)] [])
theorem t72186_ok : checkTreeNode 12 85 10 [2,1,9,0,6,7,8,0,5,0,4] [] [] t72186 = true := by
  decide +kernel
def t72185 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72185_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,8,0,5,0,4] [9] [] t72185 = true := by
  decide +kernel
def t72184 : CertTree := (.conflictDup 4 6 9 11)
theorem t72184_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,0,0,5,9,4] [] [] t72184 = true := by
  decide +kernel
def t72183 : CertTree := (.conflictDup 3 5 7 9)
theorem t72183_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,0,9,5,0,4] [] [] t72183 = true := by
  decide +kernel
def t72182 : CertTree := (.branch false t109913 [(2,t109914),(7,t109915),(9,t109916)])
theorem t72182_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,9,0,5,0,4] [] [] t72182 = true := by
  dsimp only [t72182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109913_ok,t109914_ok,t109915_ok,t109916_ok]
  decide +kernel
def t72181 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t72181_ok : checkTreeNode 12 85 10 [2,1,9,8,6,7,0,0,5,0,4] [] [] t72181 = true := by
  decide +kernel
def t72180 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72180_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,0,0,5,0,4] [9] [] t72180 = true := by
  decide +kernel
def t72179 : CertTree := (.conflictDup 3 5 9 11)
theorem t72179_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,8,0,5,9,4] [] [] t72179 = true := by
  decide +kernel
def t72178 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t72178_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,8,9,5,0,4] [] [] t72178 = true := by
  decide +kernel
def t72177 : CertTree := (.branch false t109909 [(2,t109910),(7,t109911),(9,t109912)])
theorem t72177_ok : checkTreeNode 12 85 10 [2,1,0,7,6,9,8,0,5,0,4] [] [] t72177 = true := by
  dsimp only [t72177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109909_ok,t109910_ok,t109911_ok,t109912_ok]
  decide +kernel
def t72176 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72176_ok : checkTreeNode 12 85 10 [2,1,9,7,6,0,8,0,5,0,4] [] [] t72176 = true := by
  decide +kernel
def t72175 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72175_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,8,0,5,0,4] [9] [] t72175 = true := by
  decide +kernel
def t72174 : CertTree := (.conflictDup 3 5 9 11)
theorem t72174_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,0,0,5,9,4] [] [] t72174 = true := by
  decide +kernel
def t72173 : CertTree := (.conflictDup 4 6 7 9)
theorem t72173_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,0,9,5,0,4] [] [] t72173 = true := by
  decide +kernel
def t72172 : CertTree := (.branch false t109905 [(2,t109906),(7,t109907),(9,t109908)])
theorem t72172_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,9,0,5,0,4] [] [] t72172 = true := by
  dsimp only [t72172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109905_ok,t109906_ok,t109907_ok,t109908_ok]
  decide +kernel
def t72171 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t72171_ok : checkTreeNode 12 85 10 [2,1,9,7,6,8,0,0,5,0,4] [] [] t72171 = true := by
  decide +kernel
def t72170 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72170_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,0,0,5,0,4] [9] [] t72170 = true := by
  decide +kernel
def t38751 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t38751_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,8,5,7,4] [] [] t38751 = true := by
  decide +kernel
def t38750 : CertTree := (.branch false t72226 [(2,t72227),(3,t72228),(5,t72229),(7,t72230)])
theorem t38750_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,0,5,7,4] [] [] t38750 = true := by
  dsimp only [t38750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72226_ok,t72227_ok,t72228_ok,t72229_ok,t72230_ok]
  decide +kernel
def t38749 : CertTree := (.branch false t72221 [(2,t72222),(3,t72223),(6,t72224),(7,t72225)])
theorem t38749_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,0,5,7,4] [] [] t38749 = true := by
  dsimp only [t38749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72221_ok,t72222_ok,t72223_ok,t72224_ok,t72225_ok]
  decide +kernel
def t38748 : CertTree := (.branch false t72216 [(2,t72217),(5,t72218),(6,t72219),(7,t72220)])
theorem t38748_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,0,5,7,4] [] [] t38748 = true := by
  dsimp only [t38748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72216_ok,t72217_ok,t72218_ok,t72219_ok,t72220_ok]
  decide +kernel
def t38747 : CertTree := (.conflictDup 0 3 9 11)
theorem t38747_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,0,5,7,4] [] [] t38747 = true := by
  decide +kernel
def t38746 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t38746_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,0,5,7,4] [8] [] t38746 = true := by
  decide +kernel
def t38745 : CertTree := (.conflictDup 7 9 9 11)
theorem t38745_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,7,5,8,4] [] [] t38745 = true := by
  decide +kernel
def t38744 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38744_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,7,5,0,4] [] [] t38744 = true := by
  decide +kernel
def t38743 : CertTree := (.branch false t72211 [(2,t72212),(3,t72213),(6,t72214),(9,t72215)])
theorem t38743_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,7,5,0,4] [] [] t38743 = true := by
  dsimp only [t38743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72211_ok,t72212_ok,t72213_ok,t72214_ok,t72215_ok]
  decide +kernel
def t38742 : CertTree := (.branch false t72206 [(2,t72207),(5,t72208),(6,t72209),(9,t72210)])
theorem t38742_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,7,5,0,4] [] [] t38742 = true := by
  dsimp only [t38742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72206_ok,t72207_ok,t72208_ok,t72209_ok,t72210_ok]
  decide +kernel
def t38741 : CertTree := (.dual 10003 [(870,p 0x172d4916a4134c831468a41852082902),(434,p 0x16a50f3463142108),(1739,p 0x5a943c63182108),(435,p 0x294a1e318c)] [])
theorem t38741_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,7,5,0,4] [] [] t38741 = true := by
  decide +kernel
def t38740 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t38740_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,7,5,0,4] [8] [] t38740 = true := by
  decide +kernel
def t38739 : CertTree := (.branch false t72201 [(2,t72202),(3,t72203),(5,t72204),(7,t72205)])
theorem t38739_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,0,5,8,4] [] [] t38739 = true := by
  dsimp only [t38739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72201_ok,t72202_ok,t72203_ok,t72204_ok,t72205_ok]
  decide +kernel
def t38738 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38738_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,8,5,0,4] [] [] t38738 = true := by
  decide +kernel
def t38737 : CertTree := (.branch false t72196 [(2,t72197),(3,t72198),(7,t72199),(9,t72200)])
theorem t38737_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,7,0,5,0,4] [] [] t38737 = true := by
  dsimp only [t38737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72196_ok,t72197_ok,t72198_ok,t72199_ok,t72200_ok]
  decide +kernel
def t38736 : CertTree := (.branch false t72191 [(2,t72192),(5,t72193),(7,t72194),(9,t72195)])
theorem t38736_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,7,0,5,0,4] [] [] t38736 = true := by
  dsimp only [t38736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72191_ok,t72192_ok,t72193_ok,t72194_ok,t72195_ok]
  decide +kernel
def t38735 : CertTree := (.advance 1 3 t72190)
theorem t38735_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,7,0,5,0,4] [] [] t38735 = true := by
  dsimp only [t38735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72190_ok]
  decide +kernel
def t38734 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t38734_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,0,5,0,4] [8] [] t38734 = true := by
  decide +kernel
def t38733 : CertTree := (.conflictDup 4 6 8 10)
theorem t38733_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,0,5,8,4] [] [] t38733 = true := by
  decide +kernel
def t38732 : CertTree := (.conflictDup 4 6 7 9)
theorem t38732_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,8,5,0,4] [] [] t38732 = true := by
  decide +kernel
def t38731 : CertTree := (.branch false t72185 [(2,t72186),(3,t72187),(7,t72188),(9,t72189)])
theorem t38731_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,8,0,5,0,4] [] [] t38731 = true := by
  dsimp only [t38731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72185_ok,t72186_ok,t72187_ok,t72188_ok,t72189_ok]
  decide +kernel
def t38730 : CertTree := (.branch false t72180 [(2,t72181),(6,t72182),(7,t72183),(9,t72184)])
theorem t38730_ok : checkTreeNode 12 85 9 [2,1,0,8,6,7,0,0,5,0,4] [] [] t38730 = true := by
  dsimp only [t38730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72180_ok,t72181_ok,t72182_ok,t72183_ok,t72184_ok]
  decide +kernel
def t38729 : CertTree := (.dual 10001 [(370,p 0x172d492ea92730939478c41862083102),(371,p 0x172d492a990730739468a41852082902),(1852,p 0xb94a4933c73982108)] [])
theorem t38729_ok : checkTreeNode 12 85 9 [2,1,8,0,6,7,0,0,5,0,4] [] [] t38729 = true := by
  decide +kernel
def t38728 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t38728_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,0,5,0,4] [8] [] t38728 = true := by
  decide +kernel
def t38727 : CertTree := (.conflictDup 3 5 8 10)
theorem t38727_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,0,5,8,4] [] [] t38727 = true := by
  decide +kernel
def t38726 : CertTree := (.conflictDup 3 5 7 9)
theorem t38726_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,8,5,0,4] [] [] t38726 = true := by
  decide +kernel
def t38725 : CertTree := (.branch false t72175 [(2,t72176),(5,t72177),(7,t72178),(9,t72179)])
theorem t38725_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,8,0,5,0,4] [] [] t38725 = true := by
  dsimp only [t38725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72175_ok,t72176_ok,t72177_ok,t72178_ok,t72179_ok]
  decide +kernel
def t38724 : CertTree := (.branch false t72170 [(2,t72171),(6,t72172),(7,t72173),(9,t72174)])
theorem t38724_ok : checkTreeNode 12 85 9 [2,1,0,7,6,8,0,0,5,0,4] [] [] t38724 = true := by
  dsimp only [t38724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72170_ok,t72171_ok,t72172_ok,t72173_ok,t72174_ok]
  decide +kernel
def t38723 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t38723_ok : checkTreeNode 12 85 9 [2,1,8,7,6,0,0,0,5,0,4] [] [] t38723 = true := by
  decide +kernel
def t38722 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t38722_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,0,5,0,4] [8] [] t38722 = true := by
  decide +kernel
def t19266 : CertTree := (.branch false t38746 [(2,t38747),(3,t38748),(5,t38749),(6,t38750),(7,t38751)])
theorem t19266_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,0,5,7,4] [] [] t19266 = true := by
  dsimp only [t19266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38746_ok,t38747_ok,t38748_ok,t38749_ok,t38750_ok,t38751_ok]
  decide +kernel
def t19265 : CertTree := (.branch false t38740 [(2,t38741),(3,t38742),(5,t38743),(6,t38744),(9,t38745)])
theorem t19265_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,7,5,0,4] [] [] t19265 = true := by
  dsimp only [t19265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38740_ok,t38741_ok,t38742_ok,t38743_ok,t38744_ok,t38745_ok]
  decide +kernel
def t19264 : CertTree := (.branch false t38734 [(2,t38735),(3,t38736),(5,t38737),(7,t38738),(9,t38739)])
theorem t19264_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,7,0,5,0,4] [] [] t19264 = true := by
  dsimp only [t19264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38734_ok,t38735_ok,t38736_ok,t38737_ok,t38738_ok,t38739_ok]
  decide +kernel
def t19263 : CertTree := (.branch false t38728 [(2,t38729),(3,t38730),(6,t38731),(7,t38732),(9,t38733)])
theorem t19263_ok : checkTreeNode 12 85 8 [2,1,0,0,6,7,0,0,5,0,4] [] [] t19263 = true := by
  dsimp only [t19263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38728_ok,t38729_ok,t38730_ok,t38731_ok,t38732_ok,t38733_ok]
  decide +kernel
def t19262 : CertTree := (.branch false t38722 [(2,t38723),(5,t38724),(6,t38725),(7,t38726),(9,t38727)])
theorem t19262_ok : checkTreeNode 12 85 8 [2,1,0,7,6,0,0,0,5,0,4] [] [] t19262 = true := by
  dsimp only [t19262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38722_ok,t38723_ok,t38724_ok,t38725_ok,t38726_ok,t38727_ok]
  decide +kernel
def t19261 : CertTree := (.dual 10 [(1,p 0x2e5a9255344731468a41852082902),(1,p 0x16a5113c63182108),(3,p 0xa52889e318c)] [])
theorem t19261_ok : checkTreeNode 12 85 8 [2,1,7,0,6,0,0,0,5,0,4] [] [] t19261 = true := by
  decide +kernel
def t19260 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t19260_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,0,5,0,4] [7] [] t19260 = true := by
  decide +kernel
def t8887 : CertTree := (.branch false t19260 [(2,t19261),(3,t19262),(5,t19263),(6,t19264),(7,t19265),(9,t19266)])
theorem t8887_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,0,0,5,0,4] [] [] t8887 = true := by
  dsimp only [t8887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19260_ok,t19261_ok,t19262_ok,t19263_ok,t19264_ok,t19265_ok,t19266_ok]
  decide +kernel
end Pure12L85
