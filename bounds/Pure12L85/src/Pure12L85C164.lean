import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210248 : CertTree := (.conflictDup 2 4 8 11)
theorem t210248_ok : checkTreeNode 12 85 17 [1,6,16,2,9,12,13,4,10,5,3] [] [] t210248 = true := by
  decide +kernel
def t210247 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210247_ok : checkTreeNode 12 85 17 [1,6,0,2,9,12,13,4,10,5,3] [16] [] t210247 = true := by
  decide +kernel
def t208364 : CertTree := (.branch false t210247 [(2,t210248)])
theorem t208364_ok : checkTreeNode 12 85 16 [1,6,0,2,9,12,13,4,10,5,3] [] [] t208364 = true := by
  dsimp only [t208364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210247_ok,t210248_ok]
  decide +kernel
def t202039 : CertTree := (.advance 8 10 t208364)
theorem t202039_ok : checkTreeNode 12 85 15 [1,6,0,2,9,12,13,4,10,5,3] [] [] t202039 = true := by
  dsimp only [t202039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208364_ok]
  decide +kernel
def t187703 : CertTree := (.conflictDup 3 6 8 11)
theorem t187703_ok : checkTreeNode 12 85 14 [1,6,0,2,10,9,11,4,13,5,3] [] [] t187703 = true := by
  decide +kernel
def t187702 : CertTree := (.conflictDup 2 4 6 8)
theorem t187702_ok : checkTreeNode 12 85 14 [1,6,13,2,10,9,11,4,0,5,3] [] [] t187702 = true := by
  decide +kernel
def t187701 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187701_ok : checkTreeNode 12 85 14 [1,6,0,2,10,9,11,4,0,5,3] [13] [] t187701 = true := by
  decide +kernel
def t187700 : CertTree := (.conflictDup 4 6 7 11)
theorem t187700_ok : checkTreeNode 12 85 14 [1,6,0,2,9,13,12,4,10,5,3] [] [] t187700 = true := by
  decide +kernel
def t187699 : CertTree := (.conflictDup 2 4 8 10)
theorem t187699_ok : checkTreeNode 12 85 14 [1,6,13,2,9,0,12,4,10,5,3] [] [] t187699 = true := by
  decide +kernel
def t187698 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187698_ok : checkTreeNode 12 85 14 [1,6,0,2,9,0,12,4,10,5,3] [13] [] t187698 = true := by
  decide +kernel
def t187697 : CertTree := (.advance 7 9 t202039)
theorem t187697_ok : checkTreeNode 12 85 14 [1,6,0,2,9,12,13,4,10,5,3] [] [] t187697 = true := by
  dsimp only [t187697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202039_ok]
  decide +kernel
def t187696 : CertTree := (.conflictDup 2 4 8 10)
theorem t187696_ok : checkTreeNode 12 85 14 [1,6,13,2,9,12,0,4,10,5,3] [] [] t187696 = true := by
  decide +kernel
def t187695 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187695_ok : checkTreeNode 12 85 14 [1,6,0,2,9,12,0,4,10,5,3] [13] [] t187695 = true := by
  decide +kernel
def t187694 : CertTree := (.conflictDup 3 6 8 11)
theorem t187694_ok : checkTreeNode 12 85 14 [1,6,0,2,9,10,12,4,13,5,3] [] [] t187694 = true := by
  decide +kernel
def t187693 : CertTree := (.conflictDup 0 4 5 7)
theorem t187693_ok : checkTreeNode 12 85 14 [1,6,13,2,9,10,12,4,0,5,3] [] [] t187693 = true := by
  decide +kernel
def t187692 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187692_ok : checkTreeNode 12 85 14 [1,6,0,2,9,10,12,4,0,5,3] [13] [] t187692 = true := by
  decide +kernel
def t160289 : CertTree := (.conflictDup 4 6 8 11)
theorem t160289_ok : checkTreeNode 12 85 13 [1,6,0,2,11,9,10,4,12,5,3] [] [] t160289 = true := by
  decide +kernel
def t160288 : CertTree := (.conflictDup 2 4 6 8)
theorem t160288_ok : checkTreeNode 12 85 13 [1,6,12,2,11,9,10,4,0,5,3] [] [] t160288 = true := by
  decide +kernel
def t160287 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160287_ok : checkTreeNode 12 85 13 [1,6,0,2,11,9,10,4,0,5,3] [12] [] t160287 = true := by
  decide +kernel
def t160286 : CertTree := (.branch false t187701 [(2,t187702),(8,t187703)])
theorem t160286_ok : checkTreeNode 12 85 13 [1,6,0,2,10,9,11,4,0,5,3] [] [] t160286 = true := by
  dsimp only [t160286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187701_ok,t187702_ok,t187703_ok]
  decide +kernel
def t160285 : CertTree := (.branch false t187698 [(2,t187699),(5,t187700)])
theorem t160285_ok : checkTreeNode 12 85 13 [1,6,0,2,9,0,12,4,10,5,3] [] [] t160285 = true := by
  dsimp only [t160285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187698_ok,t187699_ok,t187700_ok]
  decide +kernel
def t160284 : CertTree := (.branch false t187695 [(2,t187696),(6,t187697)])
theorem t160284_ok : checkTreeNode 12 85 13 [1,6,0,2,9,12,0,4,10,5,3] [] [] t160284 = true := by
  dsimp only [t160284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187695_ok,t187696_ok,t187697_ok]
  decide +kernel
def t160283 : CertTree := (.conflictDup 1 3 8 11)
theorem t160283_ok : checkTreeNode 12 85 13 [1,6,12,2,9,0,0,4,10,5,3] [] [] t160283 = true := by
  decide +kernel
def t160282 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160282_ok : checkTreeNode 12 85 13 [1,6,0,2,9,0,0,4,10,5,3] [12] [] t160282 = true := by
  decide +kernel
def t160281 : CertTree := (.conflictDup 3 6 7 10)
theorem t160281_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,0,4,12,5,3] [] [] t160281 = true := by
  decide +kernel
def t160280 : CertTree := (.branch false t187692 [(2,t187693),(8,t187694)])
theorem t160280_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,12,4,0,5,3] [] [] t160280 = true := by
  dsimp only [t160280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187692_ok,t187693_ok,t187694_ok]
  decide +kernel
def t160279 : CertTree := (.conflictDup 0 3 4 6)
theorem t160279_ok : checkTreeNode 12 85 13 [1,6,12,2,9,10,0,4,0,5,3] [] [] t160279 = true := by
  decide +kernel
def t160278 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160278_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,0,4,0,5,3] [12] [] t160278 = true := by
  decide +kernel
def t121917 : CertTree := (.conflictDup 5 7 8 11)
theorem t121917_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,9,4,11,5,3] [] [] t121917 = true := by
  decide +kernel
def t121916 : CertTree := (.conflictDup 3 5 6 8)
theorem t121916_ok : checkTreeNode 12 85 12 [1,6,0,2,11,10,9,4,0,5,3] [] [] t121916 = true := by
  decide +kernel
def t121915 : CertTree := (.conflictDup 2 4 6 8)
theorem t121915_ok : checkTreeNode 12 85 12 [1,6,11,2,0,10,9,4,0,5,3] [] [] t121915 = true := by
  decide +kernel
def t121914 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121914_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,9,4,0,5,3] [11] [] t121914 = true := by
  decide +kernel
def t121913 : CertTree := (.conflictDup 6 8 8 10)
theorem t121913_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,11,4,10,5,3] [] [] t121913 = true := by
  decide +kernel
def t121912 : CertTree := (.conflictDup 3 6 7 11)
theorem t121912_ok : checkTreeNode 12 85 12 [1,6,0,2,11,9,0,4,10,5,3] [] [] t121912 = true := by
  decide +kernel
def t121911 : CertTree := (.conflictDup 0 3 8 11)
theorem t121911_ok : checkTreeNode 12 85 12 [1,6,11,2,0,9,0,4,10,5,3] [] [] t121911 = true := by
  decide +kernel
def t121910 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121910_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,0,4,10,5,3] [11] [] t121910 = true := by
  decide +kernel
def t121909 : CertTree := (.conflictDup 5 7 8 11)
theorem t121909_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,10,4,11,5,3] [] [] t121909 = true := by
  decide +kernel
def t121908 : CertTree := (.branch false t160287 [(2,t160288),(8,t160289)])
theorem t121908_ok : checkTreeNode 12 85 12 [1,6,0,2,11,9,10,4,0,5,3] [] [] t121908 = true := by
  dsimp only [t121908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160287_ok,t160288_ok,t160289_ok]
  decide +kernel
def t121907 : CertTree := (.conflictDup 1 4 5 7)
theorem t121907_ok : checkTreeNode 12 85 12 [1,6,11,2,0,9,10,4,0,5,3] [] [] t121907 = true := by
  decide +kernel
def t121906 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121906_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,10,4,0,5,3] [11] [] t121906 = true := by
  decide +kernel
def t121905 : CertTree := (.conflictDup 4 6 8 11)
theorem t121905_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,0,4,11,5,3] [] [] t121905 = true := by
  decide +kernel
def t121904 : CertTree := (.advance 3 5 t160286)
theorem t121904_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,11,4,0,5,3] [] [] t121904 = true := by
  dsimp only [t121904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160286_ok]
  decide +kernel
def t121903 : CertTree := (.conflictDup 1 4 4 6)
theorem t121903_ok : checkTreeNode 12 85 12 [1,6,11,2,10,9,0,4,0,5,3] [] [] t121903 = true := by
  decide +kernel
def t121902 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121902_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,0,4,0,5,3] [11] [] t121902 = true := by
  decide +kernel
def t121901 : CertTree := (.branch false t160282 [(2,t160283),(5,t160284),(6,t160285)])
theorem t121901_ok : checkTreeNode 12 85 12 [1,6,0,2,9,0,0,4,10,5,3] [] [] t121901 = true := by
  dsimp only [t121901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160282_ok,t160283_ok,t160284_ok,t160285_ok]
  decide +kernel
def t121900 : CertTree := (.branch false t160278 [(2,t160279),(6,t160280),(8,t160281)])
theorem t121900_ok : checkTreeNode 12 85 12 [1,6,0,2,9,10,0,4,0,5,3] [] [] t121900 = true := by
  dsimp only [t121900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160278_ok,t160279_ok,t160280_ok,t160281_ok]
  decide +kernel
def t84933 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t84933_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,9,4,10,5,3] [] [] t84933 = true := by
  decide +kernel
def t84932 : CertTree := (.branch false t121914 [(2,t121915),(4,t121916),(8,t121917)])
theorem t84932_ok : checkTreeNode 12 85 11 [1,6,0,2,0,10,9,4,0,5,3] [] [] t84932 = true := by
  dsimp only [t84932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121914_ok,t121915_ok,t121916_ok,t121917_ok]
  decide +kernel
def t84931 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t84931_ok : checkTreeNode 12 85 11 [1,6,0,2,10,0,9,4,0,5,3] [] [] t84931 = true := by
  decide +kernel
def t84930 : CertTree := (.dual 5 [(1,p 0xb9494113462902946)] [])
theorem t84930_ok : checkTreeNode 12 85 11 [1,6,10,2,0,0,9,4,0,5,3] [] [] t84930 = true := by
  decide +kernel
def t84929 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84929_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,9,4,0,5,3] [10] [] t84929 = true := by
  decide +kernel
def t84928 : CertTree := (.branch false t121910 [(2,t121911),(4,t121912),(6,t121913)])
theorem t84928_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,0,4,10,5,3] [] [] t84928 = true := by
  dsimp only [t84928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121910_ok,t121911_ok,t121912_ok,t121913_ok]
  decide +kernel
def t84927 : CertTree := (.branch false t121906 [(2,t121907),(4,t121908),(8,t121909)])
theorem t84927_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,10,4,0,5,3] [] [] t84927 = true := by
  dsimp only [t84927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121906_ok,t121907_ok,t121908_ok,t121909_ok]
  decide +kernel
def t84926 : CertTree := (.branch false t121902 [(2,t121903),(6,t121904),(8,t121905)])
theorem t84926_ok : checkTreeNode 12 85 11 [1,6,0,2,10,9,0,4,0,5,3] [] [] t84926 = true := by
  dsimp only [t84926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121902_ok,t121903_ok,t121904_ok,t121905_ok]
  decide +kernel
def t84925 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t84925_ok : checkTreeNode 12 85 11 [1,6,10,2,0,9,0,4,0,5,3] [] [] t84925 = true := by
  decide +kernel
def t84924 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84924_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,0,4,0,5,3] [10] [] t84924 = true := by
  decide +kernel
def t84923 : CertTree := (.advance 3 5 t121901)
theorem t84923_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,0,4,10,5,3] [] [] t84923 = true := by
  dsimp only [t84923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121901_ok]
  decide +kernel
def t84922 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t84922_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,10,4,0,5,3] [] [] t84922 = true := by
  decide +kernel
def t84921 : CertTree := (.advance 3 5 t121900)
theorem t84921_ok : checkTreeNode 12 85 11 [1,6,0,2,9,10,0,4,0,5,3] [] [] t84921 = true := by
  dsimp only [t84921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121900_ok]
  decide +kernel
def t84920 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t84920_ok : checkTreeNode 12 85 11 [1,6,10,2,9,0,0,4,0,5,3] [] [] t84920 = true := by
  decide +kernel
def t84919 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t84919_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,0,4,0,5,3] [10] [] t84919 = true := by
  decide +kernel
def t48940 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t48940_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,0,4,9,5,3] [] [] t48940 = true := by
  decide +kernel
def t48939 : CertTree := (.branch false t84929 [(2,t84930),(4,t84931),(5,t84932),(8,t84933)])
theorem t48939_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,9,4,0,5,3] [] [] t48939 = true := by
  dsimp only [t48939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84929_ok,t84930_ok,t84931_ok,t84932_ok,t84933_ok]
  decide +kernel
def t48938 : CertTree := (.branch false t84924 [(2,t84925),(4,t84926),(6,t84927),(8,t84928)])
theorem t48938_ok : checkTreeNode 12 85 10 [1,6,0,2,0,9,0,4,0,5,3] [] [] t48938 = true := by
  dsimp only [t48938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84924_ok,t84925_ok,t84926_ok,t84927_ok,t84928_ok]
  decide +kernel
def t48937 : CertTree := (.branch false t84919 [(2,t84920),(5,t84921),(6,t84922),(8,t84923)])
theorem t48937_ok : checkTreeNode 12 85 10 [1,6,0,2,9,0,0,4,0,5,3] [] [] t48937 = true := by
  dsimp only [t48937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84919_ok,t84920_ok,t84921_ok,t84922_ok,t84923_ok]
  decide +kernel
def t48936 : CertTree := (.dual 7 [(1,p 0xb96941344d18a40a51852882942)] [])
theorem t48936_ok : checkTreeNode 12 85 10 [1,6,9,2,0,0,0,4,0,5,3] [] [] t48936 = true := by
  decide +kernel
def t48935 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t48935_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,0,4,0,5,3] [9] [] t48935 = true := by
  decide +kernel
def t25164 : CertTree := (.branch false t48935 [(2,t48936),(4,t48937),(5,t48938),(6,t48939),(8,t48940)])
theorem t25164_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,0,4,0,5,3] [] [] t25164 = true := by
  dsimp only [t25164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48935_ok,t48936_ok,t48937_ok,t48938_ok,t48939_ok,t48940_ok]
  decide +kernel
def t12286 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t12286_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,6,4,7,5,3] [] [] t12286 = true := by
  decide +kernel
def t12285 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12285_ok : checkTreeNode 12 85 8 [1,0,0,2,0,7,6,4,0,5,3] [] [] t12285 = true := by
  decide +kernel
def t12284 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t12284_ok : checkTreeNode 12 85 8 [1,0,0,2,7,0,6,4,0,5,3] [] [] t12284 = true := by
  decide +kernel
def t12283 : CertTree := (.dual 10000 [(769,p 0xb96940b49c9a2394818a3162882),(385,p 0xb94940949c89a294814a3122082),(384,p 0x1cc60e1882)] [])
theorem t12283_ok : checkTreeNode 12 85 8 [1,0,7,2,0,0,6,4,0,5,3] [] [] t12283 = true := by
  decide +kernel
def t12282 : CertTree := (.conflictDup 0 2 9 11)
theorem t12282_ok : checkTreeNode 12 85 8 [1,7,0,2,0,0,6,4,0,5,3] [] [] t12282 = true := by
  decide +kernel
def t12281 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t12281_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,6,4,0,5,3] [7] [] t12281 = true := by
  decide +kernel
def t12280 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12280_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,4,7,5,3] [] [] t12280 = true := by
  decide +kernel
def t12279 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12279_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,7,4,0,5,3] [] [] t12279 = true := by
  decide +kernel
def t12278 : CertTree := (.dual 10001 [(211,p 0xb9694172ce612728939069a3082),(578,p 0xb96941524e610728839069a3082),(264,p 0xb92940739c48a1082),(789,p 0x25290a1082)] [])
theorem t12278_ok : checkTreeNode 12 85 8 [1,0,0,2,7,6,0,4,0,5,3] [] [] t12278 = true := by
  decide +kernel
def t12277 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(556,p 0xb92941120e61a294814a3122082),(1111,p 0x39ce)] [])
theorem t12277_ok : checkTreeNode 12 85 8 [1,0,7,2,0,6,0,4,0,5,3] [] [] t12277 = true := by
  decide +kernel
def t12276 : CertTree := (.conflictDup 0 2 9 11)
theorem t12276_ok : checkTreeNode 12 85 8 [1,7,0,2,0,6,0,4,0,5,3] [] [] t12276 = true := by
  decide +kernel
def t12275 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t12275_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,4,0,5,3] [7] [] t12275 = true := by
  decide +kernel
def t12274 : CertTree := (.advance 9 11 t25164)
theorem t12274_ok : checkTreeNode 12 85 8 [1,6,0,2,0,0,0,4,0,5,3] [] [] t12274 = true := by
  dsimp only [t12274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25164_ok]
  decide +kernel
def t5174 : CertTree := (.dual 10000 [(278,p 0x5513c72905922082),(833,p 0x4d13c62905922082),(139,p 0x3cf34629048a1082),(972,p 0x3cf2c529048a1082),(556,p 0x3cd14a50a1082)] [])
theorem t5174_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,4,6,5,3] [] [] t5174 = true := by
  decide +kernel
def t5173 : CertTree := (.branch false t12281 [(1,t12282),(2,t12283),(4,t12284),(5,t12285),(8,t12286)])
theorem t5173_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,6,4,0,5,3] [] [] t5173 = true := by
  dsimp only [t5173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12281_ok,t12282_ok,t12283_ok,t12284_ok,t12285_ok,t12286_ok]
  decide +kernel
def t5172 : CertTree := (.branch false t12275 [(1,t12276),(2,t12277),(4,t12278),(6,t12279),(8,t12280)])
theorem t5172_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,0,4,0,5,3] [] [] t5172 = true := by
  dsimp only [t5172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12275_ok,t12276_ok,t12277_ok,t12278_ok,t12279_ok,t12280_ok]
  decide +kernel
def t5171 : CertTree := (.conflictDup 3 5 9 11)
theorem t5171_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,0,4,0,5,3] [] [] t5171 = true := by
  decide +kernel
def t5170 : CertTree := (.conflictDup 2 4 9 11)
theorem t5170_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,0,4,0,5,3] [] [] t5170 = true := by
  decide +kernel
def t5169 : CertTree := (.advance 0 2 t12274)
theorem t5169_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,0,4,0,5,3] [] [] t5169 = true := by
  dsimp only [t5169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12274_ok]
  decide +kernel
def t5168 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t5168_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,4,0,5,3] [6] [] t5168 = true := by
  decide +kernel
def t1833 : CertTree := (.dual 48 [(2,p 0xb96a4975d34472906962882),(1,p 0xb96a4974d13c62905922082),(2,p 0xb96a4974513c62904922082),(3,p 0xb96a49144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t1833_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,0,4,0,3] [5] [] t1833 = true := by
  decide +kernel
def t1832 : CertTree := (.branch false t5168 [(1,t5169),(2,t5170),(4,t5171),(5,t5172),(6,t5173),(8,t5174)])
theorem t1832_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,4,0,5,3] [] [] t1832 = true := by
  dsimp only [t1832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5168_ok,t5169_ok,t5170_ok,t5171_ok,t5172_ok,t5173_ok,t5174_ok]
  decide +kernel
end Pure12L85
