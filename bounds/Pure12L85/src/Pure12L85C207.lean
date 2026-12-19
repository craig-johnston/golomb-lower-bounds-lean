import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202748 : CertTree := (.conflictDup 4 6 6 9)
theorem t202748_ok : checkTreeNode 12 85 15 [1,5,0,10,13,7,2,14,4,8,3] [] [] t202748 = true := by
  decide +kernel
def t202747 : CertTree := (.conflictDup 0 3 4 6)
theorem t202747_ok : checkTreeNode 12 85 15 [1,5,14,10,13,7,2,0,4,8,3] [] [] t202747 = true := by
  decide +kernel
def t202746 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202746_ok : checkTreeNode 12 85 15 [1,5,0,10,13,7,2,0,4,8,3] [14] [] t202746 = true := by
  decide +kernel
def t202745 : CertTree := (.conflictDup 0 4 7 11)
theorem t202745_ok : checkTreeNode 12 85 15 [1,5,13,10,0,7,2,14,4,8,3] [] [] t202745 = true := by
  decide +kernel
def t202744 : CertTree := (.conflictDup 2 4 4 7)
theorem t202744_ok : checkTreeNode 12 85 15 [1,5,13,10,14,7,2,0,4,8,3] [] [] t202744 = true := by
  decide +kernel
def t202743 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202743_ok : checkTreeNode 12 85 15 [1,5,13,10,0,7,2,0,4,8,3] [14] [] t202743 = true := by
  decide +kernel
def t202742 : CertTree := (.conflictDup 6 8 8 11)
theorem t202742_ok : checkTreeNode 12 85 15 [1,5,0,11,7,8,2,14,4,9,3] [] [] t202742 = true := by
  decide +kernel
def t202741 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t202741_ok : checkTreeNode 12 85 15 [1,5,14,11,7,8,2,0,4,9,3] [] [] t202741 = true := by
  decide +kernel
def t202740 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202740_ok : checkTreeNode 12 85 15 [1,5,0,11,7,8,2,0,4,9,3] [14] [] t202740 = true := by
  decide +kernel
def t202739 : CertTree := (.conflictDup 6 8 8 11)
theorem t202739_ok : checkTreeNode 12 85 15 [1,5,0,7,11,8,2,14,4,9,3] [] [] t202739 = true := by
  decide +kernel
def t202738 : CertTree := (.conflictDup 2 4 4 7)
theorem t202738_ok : checkTreeNode 12 85 15 [1,5,14,7,11,8,2,0,4,9,3] [] [] t202738 = true := by
  decide +kernel
def t202737 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202737_ok : checkTreeNode 12 85 15 [1,5,0,7,11,8,2,0,4,9,3] [14] [] t202737 = true := by
  decide +kernel
def t189373 : CertTree := (.conflictDup 6 8 8 11)
theorem t189373_ok : checkTreeNode 12 85 14 [1,5,0,10,0,7,2,13,4,8,3] [] [] t189373 = true := by
  decide +kernel
def t189372 : CertTree := (.branch false t202746 [(2,t202747),(7,t202748)])
theorem t189372_ok : checkTreeNode 12 85 14 [1,5,0,10,13,7,2,0,4,8,3] [] [] t189372 = true := by
  dsimp only [t189372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202746_ok,t202747_ok,t202748_ok]
  decide +kernel
def t189371 : CertTree := (.branch false t202743 [(4,t202744),(7,t202745)])
theorem t189371_ok : checkTreeNode 12 85 14 [1,5,13,10,0,7,2,0,4,8,3] [] [] t189371 = true := by
  dsimp only [t189371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202743_ok,t202744_ok,t202745_ok]
  decide +kernel
def t189370 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t189370_ok : checkTreeNode 12 85 14 [1,5,0,10,0,7,2,0,4,8,3] [13] [] t189370 = true := by
  decide +kernel
def t189369 : CertTree := (.branch false t202740 [(2,t202741),(7,t202742)])
theorem t189369_ok : checkTreeNode 12 85 14 [1,5,0,11,7,8,2,0,4,9,3] [] [] t189369 = true := by
  dsimp only [t189369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202740_ok,t202741_ok,t202742_ok]
  decide +kernel
def t189368 : CertTree := (.branch false t202737 [(2,t202738),(7,t202739)])
theorem t189368_ok : checkTreeNode 12 85 14 [1,5,0,7,11,8,2,0,4,9,3] [] [] t189368 = true := by
  dsimp only [t189368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202737_ok,t202738_ok,t202739_ok]
  decide +kernel
def t162946 : CertTree := (.conflictDup 6 8 8 11)
theorem t162946_ok : checkTreeNode 12 85 13 [1,5,0,9,8,0,2,12,4,7,3] [] [] t162946 = true := by
  decide +kernel
def t162945 : CertTree := (.conflictDup 5 7 8 11)
theorem t162945_ok : checkTreeNode 12 85 13 [1,5,0,9,8,12,2,0,4,7,3] [] [] t162945 = true := by
  decide +kernel
def t162944 : CertTree := (.conflictDup 1 3 3 5)
theorem t162944_ok : checkTreeNode 12 85 13 [1,5,12,9,8,0,2,0,4,7,3] [] [] t162944 = true := by
  decide +kernel
def t162943 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162943_ok : checkTreeNode 12 85 13 [1,5,0,9,8,0,2,0,4,7,3] [12] [] t162943 = true := by
  decide +kernel
def t162942 : CertTree := (.conflictDup 6 8 8 11)
theorem t162942_ok : checkTreeNode 12 85 13 [1,5,0,8,9,0,2,12,4,7,3] [] [] t162942 = true := by
  decide +kernel
def t162941 : CertTree := (.conflictDup 5 7 8 11)
theorem t162941_ok : checkTreeNode 12 85 13 [1,5,0,8,9,12,2,0,4,7,3] [] [] t162941 = true := by
  decide +kernel
def t162940 : CertTree := (.conflictDup 1 3 3 5)
theorem t162940_ok : checkTreeNode 12 85 13 [1,5,12,8,9,0,2,0,4,7,3] [] [] t162940 = true := by
  decide +kernel
def t162939 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162939_ok : checkTreeNode 12 85 13 [1,5,0,8,9,0,2,0,4,7,3] [12] [] t162939 = true := by
  decide +kernel
def t162938 : CertTree := (.branch false t189370 [(2,t189371),(4,t189372),(7,t189373)])
theorem t162938_ok : checkTreeNode 12 85 13 [1,5,0,10,0,7,2,0,4,8,3] [] [] t162938 = true := by
  dsimp only [t162938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189370_ok,t189371_ok,t189372_ok,t189373_ok]
  decide +kernel
def t162937 : CertTree := (.conflictDup 6 8 8 10)
theorem t162937_ok : checkTreeNode 12 85 13 [1,5,0,8,11,7,2,12,4,10,3] [] [] t162937 = true := by
  decide +kernel
def t162936 : CertTree := (.conflictDup 1 3 8 11)
theorem t162936_ok : checkTreeNode 12 85 13 [1,5,12,8,11,7,2,0,4,10,3] [] [] t162936 = true := by
  decide +kernel
def t162935 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t162935_ok : checkTreeNode 12 85 13 [1,5,0,8,11,7,2,0,4,10,3] [12] [] t162935 = true := by
  decide +kernel
def t162934 : CertTree := (.advance 8 10 t189369)
theorem t162934_ok : checkTreeNode 12 85 13 [1,5,0,11,7,8,2,0,4,9,3] [] [] t162934 = true := by
  dsimp only [t162934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189369_ok]
  decide +kernel
def t162933 : CertTree := (.conflictDup 6 8 8 10)
theorem t162933_ok : checkTreeNode 12 85 13 [1,5,0,8,7,9,2,12,4,10,3] [] [] t162933 = true := by
  decide +kernel
def t162932 : CertTree := (.conflictDup 1 3 8 11)
theorem t162932_ok : checkTreeNode 12 85 13 [1,5,12,8,7,9,2,0,4,10,3] [] [] t162932 = true := by
  decide +kernel
def t162931 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t162931_ok : checkTreeNode 12 85 13 [1,5,0,8,7,9,2,0,4,10,3] [12] [] t162931 = true := by
  decide +kernel
def t162930 : CertTree := (.advance 8 10 t189368)
theorem t162930_ok : checkTreeNode 12 85 13 [1,5,0,7,11,8,2,0,4,9,3] [] [] t162930 = true := by
  dsimp only [t162930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189368_ok]
  decide +kernel
def t162929 : CertTree := (.conflictDup 6 8 9 11)
theorem t162929_ok : checkTreeNode 12 85 13 [1,5,0,7,9,8,2,12,4,11,3] [] [] t162929 = true := by
  decide +kernel
def t162928 : CertTree := (.conflictDup 0 3 8 11)
theorem t162928_ok : checkTreeNode 12 85 13 [1,5,12,7,9,8,2,0,4,11,3] [] [] t162928 = true := by
  decide +kernel
def t162927 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t162927_ok : checkTreeNode 12 85 13 [1,5,0,7,9,8,2,0,4,11,3] [12] [] t162927 = true := by
  decide +kernel
def t125038 : CertTree := (.branch false t162943 [(2,t162944),(5,t162945),(7,t162946)])
theorem t125038_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,2,0,4,7,3] [] [] t125038 = true := by
  dsimp only [t125038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162943_ok,t162944_ok,t162945_ok,t162946_ok]
  decide +kernel
def t125037 : CertTree := (.branch false t162939 [(2,t162940),(5,t162941),(7,t162942)])
theorem t125037_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,2,0,4,7,3] [] [] t125037 = true := by
  dsimp only [t125037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162939_ok,t162940_ok,t162941_ok,t162942_ok]
  decide +kernel
def t125036 : CertTree := (.advance 8 10 t162938)
theorem t125036_ok : checkTreeNode 12 85 12 [1,5,0,10,0,7,2,0,4,8,3] [] [] t125036 = true := by
  dsimp only [t125036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162938_ok]
  decide +kernel
def t125035 : CertTree := (.conflictDup 3 5 8 11)
theorem t125035_ok : checkTreeNode 12 85 12 [1,5,0,10,8,7,2,0,4,11,3] [] [] t125035 = true := by
  decide +kernel
def t125034 : CertTree := (.conflictDup 4 6 7 9)
theorem t125034_ok : checkTreeNode 12 85 12 [1,5,0,10,8,7,2,11,4,0,3] [] [] t125034 = true := by
  decide +kernel
def t125033 : CertTree := (.conflictDup 0 3 4 7)
theorem t125033_ok : checkTreeNode 12 85 12 [1,5,11,10,8,7,2,0,4,0,3] [] [] t125033 = true := by
  decide +kernel
def t125032 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t125032_ok : checkTreeNode 12 85 12 [1,5,0,10,8,7,2,0,4,0,3] [11] [] t125032 = true := by
  decide +kernel
def t125031 : CertTree := (.conflictDup 6 8 9 11)
theorem t125031_ok : checkTreeNode 12 85 12 [1,5,0,8,0,7,2,11,4,10,3] [] [] t125031 = true := by
  decide +kernel
def t125030 : CertTree := (.branch false t162935 [(2,t162936),(7,t162937)])
theorem t125030_ok : checkTreeNode 12 85 12 [1,5,0,8,11,7,2,0,4,10,3] [] [] t125030 = true := by
  dsimp only [t125030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162935_ok,t162936_ok,t162937_ok]
  decide +kernel
def t125029 : CertTree := (.conflictDup 0 3 8 11)
theorem t125029_ok : checkTreeNode 12 85 12 [1,5,11,8,0,7,2,0,4,10,3] [] [] t125029 = true := by
  decide +kernel
def t125028 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t125028_ok : checkTreeNode 12 85 12 [1,5,0,8,0,7,2,0,4,10,3] [11] [] t125028 = true := by
  decide +kernel
def t125027 : CertTree := (.conflictDup 3 5 8 11)
theorem t125027_ok : checkTreeNode 12 85 12 [1,5,0,8,10,7,2,0,4,11,3] [] [] t125027 = true := by
  decide +kernel
def t125026 : CertTree := (.conflictDup 4 6 6 9)
theorem t125026_ok : checkTreeNode 12 85 12 [1,5,0,8,10,7,2,11,4,0,3] [] [] t125026 = true := by
  decide +kernel
def t125025 : CertTree := (.conflictDup 2 4 4 7)
theorem t125025_ok : checkTreeNode 12 85 12 [1,5,11,8,10,7,2,0,4,0,3] [] [] t125025 = true := by
  decide +kernel
def t125024 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t125024_ok : checkTreeNode 12 85 12 [1,5,0,8,10,7,2,0,4,0,3] [11] [] t125024 = true := by
  decide +kernel
def t125023 : CertTree := (.conflictDup 0 3 9 11)
theorem t125023_ok : checkTreeNode 12 85 12 [1,5,8,0,10,7,2,0,4,11,3] [] [] t125023 = true := by
  decide +kernel
def t125022 : CertTree := (.conflictDup 4 6 6 9)
theorem t125022_ok : checkTreeNode 12 85 12 [1,5,8,0,10,7,2,11,4,0,3] [] [] t125022 = true := by
  decide +kernel
def t125021 : CertTree := (.conflictDup 2 4 4 7)
theorem t125021_ok : checkTreeNode 12 85 12 [1,5,8,11,10,7,2,0,4,0,3] [] [] t125021 = true := by
  decide +kernel
def t125020 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t125020_ok : checkTreeNode 12 85 12 [1,5,8,0,10,7,2,0,4,0,3] [11] [] t125020 = true := by
  decide +kernel
def t125019 : CertTree := (.conflictDup 6 8 8 10)
theorem t125019_ok : checkTreeNode 12 85 12 [1,5,0,0,7,8,2,11,4,9,3] [] [] t125019 = true := by
  decide +kernel
def t125018 : CertTree := (.advance 9 11 t162934)
theorem t125018_ok : checkTreeNode 12 85 12 [1,5,0,11,7,8,2,0,4,9,3] [] [] t125018 = true := by
  dsimp only [t125018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162934_ok]
  decide +kernel
def t125017 : CertTree := (.conflictDup 1 3 8 11)
theorem t125017_ok : checkTreeNode 12 85 12 [1,5,11,0,7,8,2,0,4,9,3] [] [] t125017 = true := by
  decide +kernel
def t125016 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t125016_ok : checkTreeNode 12 85 12 [1,5,0,0,7,8,2,0,4,9,3] [11] [] t125016 = true := by
  decide +kernel
def t125015 : CertTree := (.branch false t162931 [(2,t162932),(7,t162933)])
theorem t125015_ok : checkTreeNode 12 85 12 [1,5,0,8,7,9,2,0,4,10,3] [] [] t125015 = true := by
  dsimp only [t125015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162931_ok,t162932_ok,t162933_ok]
  decide +kernel
def t125014 : CertTree := (.conflictDup 6 8 8 10)
theorem t125014_ok : checkTreeNode 12 85 12 [1,5,0,7,0,8,2,11,4,9,3] [] [] t125014 = true := by
  decide +kernel
def t125013 : CertTree := (.advance 9 11 t162930)
theorem t125013_ok : checkTreeNode 12 85 12 [1,5,0,7,11,8,2,0,4,9,3] [] [] t125013 = true := by
  dsimp only [t125013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162930_ok]
  decide +kernel
def t125012 : CertTree := (.conflictDup 1 3 8 11)
theorem t125012_ok : checkTreeNode 12 85 12 [1,5,11,7,0,8,2,0,4,9,3] [] [] t125012 = true := by
  decide +kernel
def t125011 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t125011_ok : checkTreeNode 12 85 12 [1,5,0,7,0,8,2,0,4,9,3] [11] [] t125011 = true := by
  decide +kernel
def t125010 : CertTree := (.branch false t162927 [(2,t162928),(7,t162929)])
theorem t125010_ok : checkTreeNode 12 85 12 [1,5,0,7,9,8,2,0,4,11,3] [] [] t125010 = true := by
  dsimp only [t125010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162927_ok,t162928_ok,t162929_ok]
  decide +kernel
def t125009 : CertTree := (.conflictDup 4 6 6 9)
theorem t125009_ok : checkTreeNode 12 85 12 [1,5,0,7,9,8,2,11,4,0,3] [] [] t125009 = true := by
  decide +kernel
def t125008 : CertTree := (.conflictDup 0 3 4 6)
theorem t125008_ok : checkTreeNode 12 85 12 [1,5,11,7,9,8,2,0,4,0,3] [] [] t125008 = true := by
  decide +kernel
def t125007 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t125007_ok : checkTreeNode 12 85 12 [1,5,0,7,9,8,2,0,4,0,3] [11] [] t125007 = true := by
  decide +kernel
def t88155 : CertTree := (.advance 8 10 t125038)
theorem t88155_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,2,0,4,7,3] [] [] t88155 = true := by
  dsimp only [t88155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125038_ok]
  decide +kernel
def t88154 : CertTree := (.advance 8 10 t125037)
theorem t88154_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,2,0,4,7,3] [] [] t88154 = true := by
  dsimp only [t88154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125037_ok]
  decide +kernel
def t88153 : CertTree := (.conflictDup 6 8 8 10)
theorem t88153_ok : checkTreeNode 12 85 11 [1,5,0,0,0,7,2,10,4,8,3] [] [] t88153 = true := by
  decide +kernel
def t88152 : CertTree := (.dual 10000 [(1667,p 0x992838b1c318818c2),(1666,p 0x890838b1c318818c2),(3334,p 0x2108)] [])
theorem t88152_ok : checkTreeNode 12 85 11 [1,5,0,0,10,7,2,0,4,8,3] [] [] t88152 = true := by
  decide +kernel
def t88151 : CertTree := (.advance 9 11 t125036)
theorem t88151_ok : checkTreeNode 12 85 11 [1,5,0,10,0,7,2,0,4,8,3] [] [] t88151 = true := by
  dsimp only [t88151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125036_ok]
  decide +kernel
def t88150 : CertTree := (.conflictDup 1 3 8 11)
theorem t88150_ok : checkTreeNode 12 85 11 [1,5,10,0,0,7,2,0,4,8,3] [] [] t88150 = true := by
  decide +kernel
def t88149 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t88149_ok : checkTreeNode 12 85 11 [1,5,0,0,0,7,2,0,4,8,3] [10] [] t88149 = true := by
  decide +kernel
def t88148 : CertTree := (.conflictDup 4 7 8 11)
theorem t88148_ok : checkTreeNode 12 85 11 [1,5,0,0,8,7,2,0,4,10,3] [] [] t88148 = true := by
  decide +kernel
def t88147 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t88147_ok : checkTreeNode 12 85 11 [1,5,0,0,8,7,2,10,4,0,3] [] [] t88147 = true := by
  decide +kernel
def t88146 : CertTree := (.branch false t125032 [(2,t125033),(7,t125034),(9,t125035)])
theorem t88146_ok : checkTreeNode 12 85 11 [1,5,0,10,8,7,2,0,4,0,3] [] [] t88146 = true := by
  dsimp only [t88146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125032_ok,t125033_ok,t125034_ok,t125035_ok]
  decide +kernel
def t88145 : CertTree := (.conflictDup 1 3 4 6)
theorem t88145_ok : checkTreeNode 12 85 11 [1,5,10,0,8,7,2,0,4,0,3] [] [] t88145 = true := by
  decide +kernel
def t88144 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t88144_ok : checkTreeNode 12 85 11 [1,5,0,0,8,7,2,0,4,0,3] [10] [] t88144 = true := by
  decide +kernel
def t88143 : CertTree := (.branch false t125028 [(2,t125029),(4,t125030),(7,t125031)])
theorem t88143_ok : checkTreeNode 12 85 11 [1,5,0,8,0,7,2,0,4,10,3] [] [] t88143 = true := by
  dsimp only [t88143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125028_ok,t125029_ok,t125030_ok,t125031_ok]
  decide +kernel
def t88142 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t88142_ok : checkTreeNode 12 85 11 [1,5,0,8,0,7,2,10,4,0,3] [] [] t88142 = true := by
  decide +kernel
def t88141 : CertTree := (.branch false t125024 [(2,t125025),(7,t125026),(9,t125027)])
theorem t88141_ok : checkTreeNode 12 85 11 [1,5,0,8,10,7,2,0,4,0,3] [] [] t88141 = true := by
  dsimp only [t88141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125024_ok,t125025_ok,t125026_ok,t125027_ok]
  decide +kernel
def t88140 : CertTree := (.dual 10001 [(667,p 0x2e5a924c941c420c3c72902946),(1333,p 0x172d49264a0e21061e2948)] [])
theorem t88140_ok : checkTreeNode 12 85 11 [1,5,10,8,0,7,2,0,4,0,3] [] [] t88140 = true := by
  decide +kernel
def t88139 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t88139_ok : checkTreeNode 12 85 11 [1,5,0,8,0,7,2,0,4,0,3] [10] [] t88139 = true := by
  decide +kernel
def t88138 : CertTree := (.conflictDup 1 3 9 11)
theorem t88138_ok : checkTreeNode 12 85 11 [1,5,8,0,0,7,2,0,4,10,3] [] [] t88138 = true := by
  decide +kernel
def t88137 : CertTree := (.conflictDup 0 3 7 9)
theorem t88137_ok : checkTreeNode 12 85 11 [1,5,8,0,0,7,2,10,4,0,3] [] [] t88137 = true := by
  decide +kernel
def t88136 : CertTree := (.branch false t125020 [(3,t125021),(7,t125022),(9,t125023)])
theorem t88136_ok : checkTreeNode 12 85 11 [1,5,8,0,10,7,2,0,4,0,3] [] [] t88136 = true := by
  dsimp only [t88136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125020_ok,t125021_ok,t125022_ok,t125023_ok]
  decide +kernel
def t88135 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t88135_ok : checkTreeNode 12 85 11 [1,5,8,10,0,7,2,0,4,0,3] [] [] t88135 = true := by
  decide +kernel
def t88134 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t88134_ok : checkTreeNode 12 85 11 [1,5,8,0,0,7,2,0,4,0,3] [10] [] t88134 = true := by
  decide +kernel
def t88133 : CertTree := (.conflictDup 6 8 8 10)
theorem t88133_ok : checkTreeNode 12 85 11 [1,5,0,9,7,0,2,10,4,8,3] [] [] t88133 = true := by
  decide +kernel
def t88132 : CertTree := (.conflictDup 5 7 8 10)
theorem t88132_ok : checkTreeNode 12 85 11 [1,5,0,9,7,10,2,0,4,8,3] [] [] t88132 = true := by
  decide +kernel
def t88131 : CertTree := (.conflictDup 1 3 8 11)
theorem t88131_ok : checkTreeNode 12 85 11 [1,5,10,9,7,0,2,0,4,8,3] [] [] t88131 = true := by
  decide +kernel
def t88130 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88130_ok : checkTreeNode 12 85 11 [1,5,0,9,7,0,2,0,4,8,3] [10] [] t88130 = true := by
  decide +kernel
def t88129 : CertTree := (.branch false t125016 [(2,t125017),(3,t125018),(7,t125019)])
theorem t88129_ok : checkTreeNode 12 85 11 [1,5,0,0,7,8,2,0,4,9,3] [] [] t88129 = true := by
  dsimp only [t88129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125016_ok,t125017_ok,t125018_ok,t125019_ok]
  decide +kernel
def t88128 : CertTree := (.conflictDup 6 8 9 11)
theorem t88128_ok : checkTreeNode 12 85 11 [1,5,0,8,7,0,2,10,4,9,3] [] [] t88128 = true := by
  decide +kernel
def t88127 : CertTree := (.conflictDup 5 7 9 11)
theorem t88127_ok : checkTreeNode 12 85 11 [1,5,0,8,7,10,2,0,4,9,3] [] [] t88127 = true := by
  decide +kernel
def t88126 : CertTree := (.conflictDup 0 3 8 11)
theorem t88126_ok : checkTreeNode 12 85 11 [1,5,10,8,7,0,2,0,4,9,3] [] [] t88126 = true := by
  decide +kernel
def t88125 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88125_ok : checkTreeNode 12 85 11 [1,5,0,8,7,0,2,0,4,9,3] [10] [] t88125 = true := by
  decide +kernel
def t88124 : CertTree := (.advance 5 7 t125015)
theorem t88124_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,2,0,4,10,3] [] [] t88124 = true := by
  dsimp only [t88124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125015_ok]
  decide +kernel
def t88123 : CertTree := (.conflictDup 4 6 6 9)
theorem t88123_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,2,10,4,0,3] [] [] t88123 = true := by
  decide +kernel
def t88122 : CertTree := (.conflictDup 2 4 4 7)
theorem t88122_ok : checkTreeNode 12 85 11 [1,5,10,8,7,9,2,0,4,0,3] [] [] t88122 = true := by
  decide +kernel
def t88121 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t88121_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,2,0,4,0,3] [10] [] t88121 = true := by
  decide +kernel
def t88120 : CertTree := (.conflictDup 6 8 8 10)
theorem t88120_ok : checkTreeNode 12 85 11 [1,5,0,7,9,0,2,10,4,8,3] [] [] t88120 = true := by
  decide +kernel
def t88119 : CertTree := (.conflictDup 5 7 8 10)
theorem t88119_ok : checkTreeNode 12 85 11 [1,5,0,7,9,10,2,0,4,8,3] [] [] t88119 = true := by
  decide +kernel
def t88118 : CertTree := (.conflictDup 1 3 8 11)
theorem t88118_ok : checkTreeNode 12 85 11 [1,5,10,7,9,0,2,0,4,8,3] [] [] t88118 = true := by
  decide +kernel
def t88117 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88117_ok : checkTreeNode 12 85 11 [1,5,0,7,9,0,2,0,4,8,3] [10] [] t88117 = true := by
  decide +kernel
def t88116 : CertTree := (.branch false t125011 [(2,t125012),(4,t125013),(7,t125014)])
theorem t88116_ok : checkTreeNode 12 85 11 [1,5,0,7,0,8,2,0,4,9,3] [] [] t88116 = true := by
  dsimp only [t88116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125011_ok,t125012_ok,t125013_ok,t125014_ok]
  decide +kernel
def t88115 : CertTree := (.branch false t125007 [(2,t125008),(7,t125009),(9,t125010)])
theorem t88115_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,2,0,4,0,3] [] [] t88115 = true := by
  dsimp only [t88115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125007_ok,t125008_ok,t125009_ok,t125010_ok]
  decide +kernel
def t88114 : CertTree := (.conflictDup 6 8 9 11)
theorem t88114_ok : checkTreeNode 12 85 11 [1,5,0,7,8,0,2,10,4,9,3] [] [] t88114 = true := by
  decide +kernel
def t88113 : CertTree := (.conflictDup 5 7 9 11)
theorem t88113_ok : checkTreeNode 12 85 11 [1,5,0,7,8,10,2,0,4,9,3] [] [] t88113 = true := by
  decide +kernel
def t88112 : CertTree := (.conflictDup 0 3 8 11)
theorem t88112_ok : checkTreeNode 12 85 11 [1,5,10,7,8,0,2,0,4,9,3] [] [] t88112 = true := by
  decide +kernel
def t88111 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88111_ok : checkTreeNode 12 85 11 [1,5,0,7,8,0,2,0,4,9,3] [10] [] t88111 = true := by
  decide +kernel
def t88110 : CertTree := (.conflictDup 4 6 8 11)
theorem t88110_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,2,0,4,10,3] [] [] t88110 = true := by
  decide +kernel
def t88109 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t88109_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,2,10,4,0,3] [] [] t88109 = true := by
  decide +kernel
def t88108 : CertTree := (.conflictDup 2 4 4 6)
theorem t88108_ok : checkTreeNode 12 85 11 [1,5,10,7,8,9,2,0,4,0,3] [] [] t88108 = true := by
  decide +kernel
def t88107 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t88107_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,2,0,4,0,3] [10] [] t88107 = true := by
  decide +kernel
def t52244 : CertTree := (.conflictDup 6 8 8 10)
theorem t52244_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,2,9,4,7,3] [] [] t52244 = true := by
  decide +kernel
def t52243 : CertTree := (.dual 2501 [(139,p 0x2e5a0e2d0610828f1c83162882),(347,p 0x890838910830e1882)] [])
theorem t52243_ok : checkTreeNode 12 85 10 [1,0,5,0,9,6,2,0,4,7,3] [] [] t52243 = true := by
  decide +kernel
def t52242 : CertTree := (.conflictDup 2 4 8 11)
theorem t52242_ok : checkTreeNode 12 85 10 [1,0,5,9,0,6,2,0,4,7,3] [] [] t52242 = true := by
  decide +kernel
def t52241 : CertTree := (.conflictDup 0 2 9 11)
theorem t52241_ok : checkTreeNode 12 85 10 [1,9,5,0,0,6,2,0,4,7,3] [] [] t52241 = true := by
  decide +kernel
def t52240 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t52240_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,2,0,4,7,3] [9] [] t52240 = true := by
  decide +kernel
def t52239 : CertTree := (.conflictDup 6 8 8 10)
theorem t52239_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,9,4,7,3] [] [] t52239 = true := by
  decide +kernel
def t52238 : CertTree := (.conflictDup 5 7 8 10)
theorem t52238_ok : checkTreeNode 12 85 10 [1,5,0,0,8,9,2,0,4,7,3] [] [] t52238 = true := by
  decide +kernel
def t52237 : CertTree := (.advance 9 11 t88155)
theorem t52237_ok : checkTreeNode 12 85 10 [1,5,0,9,8,0,2,0,4,7,3] [] [] t52237 = true := by
  dsimp only [t52237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88155_ok]
  decide +kernel
def t52236 : CertTree := (.conflictDup 1 3 8 11)
theorem t52236_ok : checkTreeNode 12 85 10 [1,5,9,0,8,0,2,0,4,7,3] [] [] t52236 = true := by
  decide +kernel
def t52235 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t52235_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,0,4,7,3] [9] [] t52235 = true := by
  decide +kernel
def t52234 : CertTree := (.conflictDup 6 8 8 10)
theorem t52234_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,9,4,7,3] [] [] t52234 = true := by
  decide +kernel
def t52233 : CertTree := (.conflictDup 5 7 8 10)
theorem t52233_ok : checkTreeNode 12 85 10 [1,5,0,8,0,9,2,0,4,7,3] [] [] t52233 = true := by
  decide +kernel
def t52232 : CertTree := (.advance 9 11 t88154)
theorem t52232_ok : checkTreeNode 12 85 10 [1,5,0,8,9,0,2,0,4,7,3] [] [] t52232 = true := by
  dsimp only [t52232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88154_ok]
  decide +kernel
def t52231 : CertTree := (.conflictDup 1 3 8 11)
theorem t52231_ok : checkTreeNode 12 85 10 [1,5,9,8,0,0,2,0,4,7,3] [] [] t52231 = true := by
  decide +kernel
def t52230 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t52230_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,0,4,7,3] [9] [] t52230 = true := by
  decide +kernel
def t52229 : CertTree := (.branch false t88149 [(2,t88150),(3,t88151),(4,t88152),(7,t88153)])
theorem t52229_ok : checkTreeNode 12 85 10 [1,5,0,0,0,7,2,0,4,8,3] [] [] t52229 = true := by
  dsimp only [t52229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88149_ok,t88150_ok,t88151_ok,t88152_ok,t88153_ok]
  decide +kernel
def t52228 : CertTree := (.branch false t88144 [(2,t88145),(3,t88146),(7,t88147),(9,t88148)])
theorem t52228_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,2,0,4,0,3] [] [] t52228 = true := by
  dsimp only [t52228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88144_ok,t88145_ok,t88146_ok,t88147_ok,t88148_ok]
  decide +kernel
def t52227 : CertTree := (.branch false t88139 [(2,t88140),(4,t88141),(7,t88142),(9,t88143)])
theorem t52227_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,2,0,4,0,3] [] [] t52227 = true := by
  dsimp only [t52227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88139_ok,t88140_ok,t88141_ok,t88142_ok,t88143_ok]
  decide +kernel
def t52226 : CertTree := (.branch false t88134 [(3,t88135),(4,t88136),(7,t88137),(9,t88138)])
theorem t52226_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,2,0,4,0,3] [] [] t52226 = true := by
  dsimp only [t52226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88134_ok,t88135_ok,t88136_ok,t88137_ok,t88138_ok]
  decide +kernel
def t52225 : CertTree := (.conflictDup 6 8 9 11)
theorem t52225_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,2,9,4,8,3] [] [] t52225 = true := by
  decide +kernel
def t52224 : CertTree := (.conflictDup 5 7 9 11)
theorem t52224_ok : checkTreeNode 12 85 10 [1,5,0,0,7,9,2,0,4,8,3] [] [] t52224 = true := by
  decide +kernel
def t52223 : CertTree := (.branch false t88130 [(2,t88131),(5,t88132),(7,t88133)])
theorem t52223_ok : checkTreeNode 12 85 10 [1,5,0,9,7,0,2,0,4,8,3] [] [] t52223 = true := by
  dsimp only [t52223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88130_ok,t88131_ok,t88132_ok,t88133_ok]
  decide +kernel
def t52222 : CertTree := (.conflictDup 0 3 8 11)
theorem t52222_ok : checkTreeNode 12 85 10 [1,5,9,0,7,0,2,0,4,8,3] [] [] t52222 = true := by
  decide +kernel
def t52221 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t52221_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,2,0,4,8,3] [9] [] t52221 = true := by
  decide +kernel
def t52220 : CertTree := (.advance 5 7 t88129)
theorem t52220_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,2,0,4,9,3] [] [] t52220 = true := by
  dsimp only [t52220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88129_ok]
  decide +kernel
def t52219 : CertTree := (.conflictDup 4 6 6 9)
theorem t52219_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,2,9,4,0,3] [] [] t52219 = true := by
  decide +kernel
def t52218 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t52218_ok : checkTreeNode 12 85 10 [1,5,0,9,7,8,2,0,4,0,3] [] [] t52218 = true := by
  decide +kernel
def t52217 : CertTree := (.conflictDup 0 3 4 6)
theorem t52217_ok : checkTreeNode 12 85 10 [1,5,9,0,7,8,2,0,4,0,3] [] [] t52217 = true := by
  decide +kernel
def t52216 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t52216_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,2,0,4,0,3] [9] [] t52216 = true := by
  decide +kernel
def t52215 : CertTree := (.branch false t88125 [(2,t88126),(5,t88127),(7,t88128)])
theorem t52215_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,2,0,4,9,3] [] [] t52215 = true := by
  dsimp only [t52215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88125_ok,t88126_ok,t88127_ok,t88128_ok]
  decide +kernel
def t52214 : CertTree := (.conflictDup 3 5 6 9)
theorem t52214_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,2,9,4,0,3] [] [] t52214 = true := by
  decide +kernel
def t52213 : CertTree := (.branch false t88121 [(2,t88122),(7,t88123),(9,t88124)])
theorem t52213_ok : checkTreeNode 12 85 10 [1,5,0,8,7,9,2,0,4,0,3] [] [] t52213 = true := by
  dsimp only [t52213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88121_ok,t88122_ok,t88123_ok,t88124_ok]
  decide +kernel
def t52212 : CertTree := (.conflictDup 0 3 3 5)
theorem t52212_ok : checkTreeNode 12 85 10 [1,5,9,8,7,0,2,0,4,0,3] [] [] t52212 = true := by
  decide +kernel
def t52211 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52211_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,2,0,4,0,3] [9] [] t52211 = true := by
  decide +kernel
def t52210 : CertTree := (.conflictDup 1 3 8 10)
theorem t52210_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,2,0,4,9,3] [] [] t52210 = true := by
  decide +kernel
def t52209 : CertTree := (.conflictDup 1 3 7 9)
theorem t52209_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,2,9,4,0,3] [] [] t52209 = true := by
  decide +kernel
def t52208 : CertTree := (.dual 40 [(1,p 0xb96a4972d0712830941478e41872083902),(4,p 0xb96a4932507162106),(4,p 0xb96a4932107162106)] [])
theorem t52208_ok : checkTreeNode 12 85 10 [1,5,8,0,7,9,2,0,4,0,3] [] [] t52208 = true := by
  decide +kernel
def t52207 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t52207_ok : checkTreeNode 12 85 10 [1,5,8,9,7,0,2,0,4,0,3] [] [] t52207 = true := by
  decide +kernel
def t52206 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t52206_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,2,0,4,0,3] [9] [] t52206 = true := by
  decide +kernel
def t52205 : CertTree := (.conflictDup 6 8 9 11)
theorem t52205_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,2,9,4,8,3] [] [] t52205 = true := by
  decide +kernel
def t52204 : CertTree := (.conflictDup 5 7 9 11)
theorem t52204_ok : checkTreeNode 12 85 10 [1,5,0,7,0,9,2,0,4,8,3] [] [] t52204 = true := by
  decide +kernel
def t52203 : CertTree := (.branch false t88117 [(2,t88118),(5,t88119),(7,t88120)])
theorem t52203_ok : checkTreeNode 12 85 10 [1,5,0,7,9,0,2,0,4,8,3] [] [] t52203 = true := by
  dsimp only [t52203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88117_ok,t88118_ok,t88119_ok,t88120_ok]
  decide +kernel
def t52202 : CertTree := (.conflictDup 0 3 8 11)
theorem t52202_ok : checkTreeNode 12 85 10 [1,5,9,7,0,0,2,0,4,8,3] [] [] t52202 = true := by
  decide +kernel
def t52201 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t52201_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,2,0,4,8,3] [9] [] t52201 = true := by
  decide +kernel
def t52200 : CertTree := (.advance 5 7 t88116)
theorem t52200_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,2,0,4,9,3] [] [] t52200 = true := by
  dsimp only [t52200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88116_ok]
  decide +kernel
def t52199 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52199_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,2,9,4,0,3] [] [] t52199 = true := by
  decide +kernel
def t52198 : CertTree := (.advance 5 7 t88115)
theorem t52198_ok : checkTreeNode 12 85 10 [1,5,0,7,9,8,2,0,4,0,3] [] [] t52198 = true := by
  dsimp only [t52198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88115_ok]
  decide +kernel
def t52197 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t52197_ok : checkTreeNode 12 85 10 [1,5,9,7,0,8,2,0,4,0,3] [] [] t52197 = true := by
  decide +kernel
def t52196 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t52196_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,2,0,4,0,3] [9] [] t52196 = true := by
  decide +kernel
def t52195 : CertTree := (.branch false t88111 [(2,t88112),(5,t88113),(7,t88114)])
theorem t52195_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,2,0,4,9,3] [] [] t52195 = true := by
  dsimp only [t52195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88111_ok,t88112_ok,t88113_ok,t88114_ok]
  decide +kernel
def t52194 : CertTree := (.conflictDup 3 5 6 9)
theorem t52194_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,2,9,4,0,3] [] [] t52194 = true := by
  decide +kernel
def t52193 : CertTree := (.branch false t88107 [(2,t88108),(7,t88109),(9,t88110)])
theorem t52193_ok : checkTreeNode 12 85 10 [1,5,0,7,8,9,2,0,4,0,3] [] [] t52193 = true := by
  dsimp only [t52193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88107_ok,t88108_ok,t88109_ok,t88110_ok]
  decide +kernel
def t52192 : CertTree := (.conflictDup 0 3 3 5)
theorem t52192_ok : checkTreeNode 12 85 10 [1,5,9,7,8,0,2,0,4,0,3] [] [] t52192 = true := by
  decide +kernel
def t52191 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t52191_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,2,0,4,0,3] [9] [] t52191 = true := by
  decide +kernel
def t27506 : CertTree := (.branch false t52240 [(1,t52241),(3,t52242),(4,t52243),(7,t52244)])
theorem t27506_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,2,0,4,7,3] [] [] t27506 = true := by
  dsimp only [t27506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52240_ok,t52241_ok,t52242_ok,t52243_ok,t52244_ok]
  decide +kernel
def t27505 : CertTree := (.conflictDup 6 8 9 11)
theorem t27505_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,8,4,7,3] [] [] t27505 = true := by
  decide +kernel
def t27504 : CertTree := (.conflictDup 5 7 9 11)
theorem t27504_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,2,0,4,7,3] [] [] t27504 = true := by
  decide +kernel
def t27503 : CertTree := (.branch false t52235 [(2,t52236),(3,t52237),(5,t52238),(7,t52239)])
theorem t27503_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,2,0,4,7,3] [] [] t27503 = true := by
  dsimp only [t27503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52235_ok,t52236_ok,t52237_ok,t52238_ok,t52239_ok]
  decide +kernel
def t27502 : CertTree := (.branch false t52230 [(2,t52231),(4,t52232),(5,t52233),(7,t52234)])
theorem t27502_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,2,0,4,7,3] [] [] t27502 = true := by
  dsimp only [t27502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52230_ok,t52231_ok,t52232_ok,t52233_ok,t52234_ok]
  decide +kernel
def t27501 : CertTree := (.conflictDup 0 3 8 11)
theorem t27501_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,2,0,4,7,3] [] [] t27501 = true := by
  decide +kernel
def t27500 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t27500_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,0,4,7,3] [8] [] t27500 = true := by
  decide +kernel
def t27499 : CertTree := (.advance 5 7 t52229)
theorem t27499_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,2,0,4,8,3] [] [] t27499 = true := by
  dsimp only [t27499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52229_ok]
  decide +kernel
def t27498 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t27498_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,2,8,4,0,3] [] [] t27498 = true := by
  decide +kernel
def t27497 : CertTree := (.advance 5 7 t52228)
theorem t27497_ok : checkTreeNode 12 85 9 [1,5,0,0,8,7,2,0,4,0,3] [] [] t27497 = true := by
  dsimp only [t27497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52228_ok]
  decide +kernel
def t27496 : CertTree := (.advance 5 7 t52227)
theorem t27496_ok : checkTreeNode 12 85 9 [1,5,0,8,0,7,2,0,4,0,3] [] [] t27496 = true := by
  dsimp only [t27496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52227_ok]
  decide +kernel
def t27495 : CertTree := (.advance 5 7 t52226)
theorem t27495_ok : checkTreeNode 12 85 9 [1,5,8,0,0,7,2,0,4,0,3] [] [] t27495 = true := by
  dsimp only [t27495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52226_ok]
  decide +kernel
def t27494 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t27494_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,2,0,4,0,3] [8] [] t27494 = true := by
  decide +kernel
def t27493 : CertTree := (.branch false t52221 [(2,t52222),(3,t52223),(5,t52224),(7,t52225)])
theorem t27493_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,2,0,4,8,3] [] [] t27493 = true := by
  dsimp only [t27493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52221_ok,t52222_ok,t52223_ok,t52224_ok,t52225_ok]
  decide +kernel
def t27492 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t27492_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,2,8,4,0,3] [] [] t27492 = true := by
  decide +kernel
def t27491 : CertTree := (.branch false t52216 [(2,t52217),(3,t52218),(7,t52219),(9,t52220)])
theorem t27491_ok : checkTreeNode 12 85 9 [1,5,0,0,7,8,2,0,4,0,3] [] [] t27491 = true := by
  dsimp only [t27491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52216_ok,t52217_ok,t52218_ok,t52219_ok,t52220_ok]
  decide +kernel
def t27490 : CertTree := (.branch false t52211 [(2,t52212),(5,t52213),(7,t52214),(9,t52215)])
theorem t27490_ok : checkTreeNode 12 85 9 [1,5,0,8,7,0,2,0,4,0,3] [] [] t27490 = true := by
  dsimp only [t27490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52211_ok,t52212_ok,t52213_ok,t52214_ok,t52215_ok]
  decide +kernel
def t27489 : CertTree := (.branch false t52206 [(3,t52207),(5,t52208),(7,t52209),(9,t52210)])
theorem t27489_ok : checkTreeNode 12 85 9 [1,5,8,0,7,0,2,0,4,0,3] [] [] t27489 = true := by
  dsimp only [t27489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52206_ok,t52207_ok,t52208_ok,t52209_ok,t52210_ok]
  decide +kernel
def t27488 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27488_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,2,0,4,0,3] [8] [] t27488 = true := by
  decide +kernel
def t27487 : CertTree := (.branch false t52201 [(2,t52202),(4,t52203),(5,t52204),(7,t52205)])
theorem t27487_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,2,0,4,8,3] [] [] t27487 = true := by
  dsimp only [t27487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52201_ok,t52202_ok,t52203_ok,t52204_ok,t52205_ok]
  decide +kernel
def t27486 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27486_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,2,8,4,0,3] [] [] t27486 = true := by
  decide +kernel
def t27485 : CertTree := (.branch false t52196 [(2,t52197),(4,t52198),(7,t52199),(9,t52200)])
theorem t27485_ok : checkTreeNode 12 85 9 [1,5,0,7,0,8,2,0,4,0,3] [] [] t27485 = true := by
  dsimp only [t27485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52196_ok,t52197_ok,t52198_ok,t52199_ok,t52200_ok]
  decide +kernel
def t27484 : CertTree := (.branch false t52191 [(2,t52192),(5,t52193),(7,t52194),(9,t52195)])
theorem t27484_ok : checkTreeNode 12 85 9 [1,5,0,7,8,0,2,0,4,0,3] [] [] t27484 = true := by
  dsimp only [t27484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52191_ok,t52192_ok,t52193_ok,t52194_ok,t52195_ok]
  decide +kernel
def t27483 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27483_ok : checkTreeNode 12 85 9 [1,5,8,7,0,0,2,0,4,0,3] [] [] t27483 = true := by
  decide +kernel
def t27482 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27482_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,2,0,4,0,3] [8] [] t27482 = true := by
  decide +kernel
def t13830 : CertTree := (.conflictDup 6 8 9 11)
theorem t13830_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,2,7,4,6,3] [] [] t13830 = true := by
  decide +kernel
def t13829 : CertTree := (.conflictDup 5 7 9 11)
theorem t13829_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,2,0,4,6,3] [] [] t13829 = true := by
  decide +kernel
def t13828 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13828_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,2,0,4,6,3] [] [] t13828 = true := by
  decide +kernel
def t13827 : CertTree := (.dual 10000 [(714,p 0x5cb41c99e39481ca3162882),(238,p 0x5cb41c89e314814a3122082),(715,p 0x10840f14a50e1882)] [])
theorem t13827_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,2,0,4,6,3] [] [] t13827 = true := by
  decide +kernel
def t13826 : CertTree := (.conflictDup 0 3 8 11)
theorem t13826_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,2,0,4,6,3] [] [] t13826 = true := by
  decide +kernel
def t13825 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t13825_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,2,0,4,6,3] [7] [] t13825 = true := by
  decide +kernel
def t13824 : CertTree := (.advance 5 7 t27506)
theorem t13824_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,2,0,4,7,3] [] [] t13824 = true := by
  dsimp only [t13824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27506_ok]
  decide +kernel
def t13823 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t13823_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,2,7,4,0,3] [] [] t13823 = true := by
  decide +kernel
def t13822 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682931c831e3882),(1250,p 0x172d4922420e14840e1882)] [])
theorem t13822_ok : checkTreeNode 12 85 8 [1,0,5,0,7,6,2,0,4,0,3] [] [] t13822 = true := by
  decide +kernel
def t13821 : CertTree := (.dual 9999 [(417,p 0x172d492e520e25061e39481ca3122082),(520,p 0x172d492e4a0e21061e314814a3122082),(521,p 0x172d49264a0e21061e314814a3122082),(625,p 0x1729490a1082)] [])
theorem t13821_ok : checkTreeNode 12 85 8 [1,0,5,7,0,6,2,0,4,0,3] [] [] t13821 = true := by
  decide +kernel
def t13820 : CertTree := (.conflictDup 0 2 5 7)
theorem t13820_ok : checkTreeNode 12 85 8 [1,7,5,0,0,6,2,0,4,0,3] [] [] t13820 = true := by
  decide +kernel
def t13819 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t13819_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,2,0,4,0,3] [7] [] t13819 = true := by
  decide +kernel
def t13818 : CertTree := (.branch false t27500 [(2,t27501),(3,t27502),(4,t27503),(5,t27504),(7,t27505)])
theorem t13818_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,2,0,4,7,3] [] [] t13818 = true := by
  dsimp only [t13818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27500_ok,t27501_ok,t27502_ok,t27503_ok,t27504_ok,t27505_ok]
  decide +kernel
def t13817 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t13817_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,2,7,4,0,3] [] [] t13817 = true := by
  decide +kernel
def t13816 : CertTree := (.branch false t27494 [(2,t27495),(3,t27496),(4,t27497),(7,t27498),(9,t27499)])
theorem t13816_ok : checkTreeNode 12 85 8 [1,5,0,0,0,7,2,0,4,0,3] [] [] t13816 = true := by
  dsimp only [t13816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27494_ok,t27495_ok,t27496_ok,t27497_ok,t27498_ok,t27499_ok]
  decide +kernel
def t13815 : CertTree := (.branch false t27488 [(2,t27489),(3,t27490),(5,t27491),(7,t27492),(9,t27493)])
theorem t13815_ok : checkTreeNode 12 85 8 [1,5,0,0,7,0,2,0,4,0,3] [] [] t13815 = true := by
  dsimp only [t13815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27488_ok,t27489_ok,t27490_ok,t27491_ok,t27492_ok,t27493_ok]
  decide +kernel
def t13814 : CertTree := (.branch false t27482 [(2,t27483),(4,t27484),(5,t27485),(7,t27486),(9,t27487)])
theorem t13814_ok : checkTreeNode 12 85 8 [1,5,0,7,0,0,2,0,4,0,3] [] [] t13814 = true := by
  dsimp only [t13814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27482_ok,t27483_ok,t27484_ok,t27485_ok,t27486_ok,t27487_ok]
  decide +kernel
def t13813 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58841842082102),(1,p 0xb96a49325071e7962106)] [])
theorem t13813_ok : checkTreeNode 12 85 8 [1,5,7,0,0,0,2,0,4,0,3] [] [] t13813 = true := by
  decide +kernel
def t13812 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t13812_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,2,0,4,0,3] [7] [] t13812 = true := by
  decide +kernel
def t6242 : CertTree := (.branch false t13825 [(1,t13826),(3,t13827),(4,t13828),(5,t13829),(7,t13830)])
theorem t6242_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,0,4,6,3] [] [] t6242 = true := by
  dsimp only [t6242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13825_ok,t13826_ok,t13827_ok,t13828_ok,t13829_ok,t13830_ok]
  decide +kernel
def t6241 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t6241_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,6,4,0,3] [] [] t6241 = true := by
  decide +kernel
def t6240 : CertTree := (.branch false t13819 [(1,t13820),(3,t13821),(4,t13822),(7,t13823),(9,t13824)])
theorem t6240_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,2,0,4,0,3] [] [] t6240 = true := by
  dsimp only [t6240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13819_ok,t13820_ok,t13821_ok,t13822_ok,t13823_ok,t13824_ok]
  decide +kernel
def t6239 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6239_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,2,0,4,0,3] [] [] t6239 = true := by
  decide +kernel
def t6238 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6238_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,2,0,4,0,3] [] [] t6238 = true := by
  decide +kernel
def t6237 : CertTree := (.dual 10001 [(68,p 0x2e5a925cb41c99e58a41842082102),(405,p 0x2e5a924c941c89e58a41842082102),(608,p 0x2e5a924c941c79e58a41842082102),(811,p 0xb96a49325071e7962106),(405,p 0xb96a49325071e7922106),(135,p 0x172d491e5922106)] [])
theorem t6237_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,2,0,4,0,3] [] [] t6237 = true := by
  decide +kernel
def t6236 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t6236_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,0,4,0,3] [6] [] t6236 = true := by
  decide +kernel
def t6235 : CertTree := (.branch false t13812 [(2,t13813),(3,t13814),(4,t13815),(5,t13816),(7,t13817),(9,t13818)])
theorem t6235_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,2,0,4,0,3] [] [] t6235 = true := by
  dsimp only [t6235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13812_ok,t13813_ok,t13814_ok,t13815_ok,t13816_ok,t13817_ok,t13818_ok]
  decide +kernel
def t2319 : CertTree := (.branch false t6236 [(1,t6237),(3,t6238),(4,t6239),(5,t6240),(7,t6241),(9,t6242)])
theorem t2319_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,2,0,4,0,3] [] [] t2319 = true := by
  dsimp only [t2319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6236_ok,t6237_ok,t6238_ok,t6239_ok,t6240_ok,t6241_ok,t6242_ok]
  decide +kernel
def t2318 : CertTree := (.advance 0 2 t6235)
theorem t2318_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,2,0,4,0,3] [] [] t2318 = true := by
  dsimp only [t2318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6235_ok]
  decide +kernel
end Pure12L85
