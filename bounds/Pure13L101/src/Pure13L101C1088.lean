import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7140 : Forces 13 101 7 [1,0,0,3,0,4,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc4472905962882),(1,p 0x1964c5249a641cc3c62904922082),(1,p 0x64c5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step34935 : Forces 13 101 9 [1,6,0,3,0,4,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34936 : Forces 13 101 9 [1,6,8,3,0,4,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step34937 : Forces 13 101 9 [1,6,0,3,8,4,0,0,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730839439c834618830c2),(834,p 0x19294a2239ce),(833,p 0x64a52839ce)] ?_
  decide +kernel

theorem step34938 : Forces 13 101 9 [1,6,0,3,0,4,8,0,5,0,0,2] [] Required := by
  refine priced 10003 [(357,p 0x65931492a4a0e25061e394834518828c2),(1072,p 0x65931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step34939 : Forces 13 101 9 [1,6,0,3,0,4,0,8,5,0,0,2] [] Required := by
  refine priced 10004 [(556,p 0x659314918a41528e622414834618830c2),(370,p 0x659314916a41324e61a314824418820c2),(185,p 0x659294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step34940 : Forces 13 101 9 [1,6,0,3,0,4,0,0,5,8,0,2] [] Required := by
  refine priced 10000 [(171,p 0x64c5a862d265524e622394834618830c2),(308,p 0x64c5a862d265324e61e39482c418820c2),(754,p 0x64c5a862d255320e61e394824418820c2),(85,p 0x64c5a862d254f1ce61a314824418820c2),(189,p 0x64c5a862d254f1ce61a314824318818c2)] ?_
  decide +kernel

theorem step74589 : Forces 13 101 10 [1,6,0,3,0,4,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74590 : Forces 13 101 10 [1,6,9,3,0,4,0,0,5,0,8,2] [] Required := by
  refine priced 10003 [(571,p 0x1931492a992730f1ca40c51852882942),(858,p 0x64c524aa649cc3462902946)] ?_
  decide +kernel

theorem step74591 : Forces 13 101 10 [1,6,0,3,9,4,0,0,5,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839441c834618830c2),(834,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step74592 : Forces 13 101 10 [1,6,0,3,0,4,9,0,5,0,8,2] [] Required := by
  refine priced 10003 [(625,p 0x1931492a4a0e25061e39482c418820c2),(313,p 0x1931492a4a0e25061e394824418820c2),(312,p 0x193149264a0e25061e394824418820c2),(313,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74593 : Forces 13 101 10 [1,6,0,3,0,4,0,9,5,0,8,2] [] Required := by
  refine priced 100 [(2,p 0x19314918a41528e626414834618830c2),(1,p 0x19314918a41324e61e394834518828c2),(3,p 0x19314918a41324e61e394834418820c2),(6,p 0x19314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74594 : Forces 13 101 10 [1,6,0,3,0,4,0,0,5,9,8,2] [] Required := by
  refine priced 9999 [(667,p 0x65324e61e394834418820c2),(666,p 0x55320e61e39482c418820c2)] ?_
  decide +kernel

theorem step34941 : Forces 13 101 9 [1,6,0,3,0,4,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step74589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74590⟩, True.intro⟩, step74591⟩, True.intro⟩, step74592⟩, step74593⟩, True.intro⟩, step74594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15553 : Forces 13 101 8 [1,6,0,3,0,4,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step34935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34936⟩, True.intro⟩, step34937⟩, True.intro⟩, step34938⟩, step34939⟩, True.intro⟩, step34940⟩, step34941⟩, True.intro⟩
  decide +kernel

theorem step7141 : Forces 13 101 7 [1,6,0,3,0,4,0,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15553
  decide +kernel

theorem step7142 : Forces 13 101 7 [1,0,6,3,0,4,0,0,5,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step7143 : Forces 13 101 7 [1,0,0,3,6,4,0,0,5,0,0,2] [] Required := by
  refine priced 9997 [(21,p 0xcb2629265728e612728939079e3882),(928,p 0xcb2629265324e61072873905962882),(190,p 0xcb262924cf1ce60e72873905922082),(253,p 0xc94a50f1ce60a1082)] ?_
  decide +kernel

theorem step7144 : Forces 13 101 7 [1,0,0,3,0,4,6,0,5,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step7145 : Forces 13 101 7 [1,0,0,3,0,4,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7146 : Forces 13 101 7 [1,0,0,3,0,4,0,0,5,6,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step7147 : Forces 13 101 7 [1,0,0,3,0,4,0,0,5,0,6,2] [] Required := by
  refine priced 10001 [(625,p 0x64c524ca649cc3c72906962082),(625,p 0x64c524aa649cc3c72905922082),(938,p 0xa1082)] ?_
  decide +kernel

theorem step2867 : Forces 13 101 6 [1,0,0,3,0,4,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7141⟩, step7142⟩, True.intro⟩, step7143⟩, True.intro⟩, step7144⟩, step7145⟩, True.intro⟩, step7146⟩, step7147⟩, True.intro⟩
  decide +kernel

theorem step7148 : Forces 13 101 7 [1,0,0,3,0,4,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step34942 : Forces 13 101 9 [1,6,0,3,0,4,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34943 : Forces 13 101 9 [1,6,8,3,0,4,0,0,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step34944 : Forces 13 101 9 [1,6,0,3,8,4,0,0,0,5,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step74595 : Forces 13 101 10 [1,6,0,3,0,4,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74596 : Forces 13 101 10 [1,6,9,3,0,4,8,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74597 : Forces 13 101 10 [1,6,0,3,9,4,8,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step134469 : Forces 13 101 11 [1,6,0,3,0,4,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134470 : Forces 13 101 11 [1,6,10,3,0,4,8,9,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step134471 : Forces 13 101 11 [1,6,0,3,10,4,8,9,0,5,0,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step134472 : Forces 13 101 11 [1,6,0,3,0,4,8,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134473 : Forces 13 101 11 [1,6,0,3,0,4,8,9,0,5,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step74598 : Forces 13 101 10 [1,6,0,3,0,4,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step134469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134470⟩, True.intro⟩, step134471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134472⟩, True.intro⟩, step134473⟩, True.intro⟩
  decide +kernel

theorem step74599 : Forces 13 101 10 [1,6,0,3,0,4,8,0,9,5,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134474 : Forces 13 101 11 [1,6,0,3,0,4,8,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134475 : Forces 13 101 11 [1,6,10,3,0,4,8,0,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step134476 : Forces 13 101 11 [1,6,0,3,10,4,8,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step376987 : Forces 13 101 14 [1,6,0,3,0,4,8,10,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step376988 : Forces 13 101 14 [1,6,13,3,0,4,8,10,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step376989 : Forces 13 101 14 [1,6,0,3,13,4,8,10,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step376990 : Forces 13 101 14 [1,6,0,3,0,4,8,10,13,5,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step303334 : Forces 13 101 13 [1,6,0,3,0,4,8,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step376987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376988⟩, True.intro⟩, step376989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210753 : Forces 13 101 12 [1,6,0,3,0,4,8,10,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step303334
  decide +kernel

theorem step134477 : Forces 13 101 11 [1,6,0,3,0,4,8,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step210753
  decide +kernel

theorem step134478 : Forces 13 101 11 [1,6,0,3,0,4,8,0,10,5,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74600 : Forces 13 101 10 [1,6,0,3,0,4,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step134474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134475⟩, True.intro⟩, step134476⟩, True.intro⟩, True.intro⟩, step134477⟩, step134478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34945 : Forces 13 101 9 [1,6,0,3,0,4,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step74595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74596⟩, True.intro⟩, step74597⟩, True.intro⟩, True.intro⟩, step74598⟩, step74599⟩, True.intro⟩, step74600⟩, True.intro⟩
  decide +kernel

theorem step74601 : Forces 13 101 10 [1,6,0,3,0,4,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74602 : Forces 13 101 10 [1,6,9,3,0,4,0,8,0,5,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74603 : Forces 13 101 10 [1,6,0,3,9,4,0,8,0,5,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134479 : Forces 13 101 11 [1,6,0,3,0,4,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134480 : Forces 13 101 11 [1,6,10,3,0,4,9,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step134481 : Forces 13 101 11 [1,6,0,3,10,4,9,8,0,5,0,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step134482 : Forces 13 101 11 [1,6,0,3,0,4,9,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134483 : Forces 13 101 11 [1,6,0,3,0,4,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step74604 : Forces 13 101 10 [1,6,0,3,0,4,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step134479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134480⟩, True.intro⟩, step134481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134482⟩, True.intro⟩, step134483⟩, True.intro⟩
  decide +kernel

theorem step74605 : Forces 13 101 10 [1,6,0,3,0,4,0,8,9,5,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134484 : Forces 13 101 11 [1,6,0,3,0,4,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134485 : Forces 13 101 11 [1,6,10,3,0,4,0,8,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step134486 : Forces 13 101 11 [1,6,0,3,10,4,0,8,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step134487 : Forces 13 101 11 [1,6,0,3,0,4,10,8,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step134488 : Forces 13 101 11 [1,6,0,3,0,4,0,8,10,5,9,2] [] Required := by
  refine priced 10001 [(526,p 0x1320e61e31482c418820c2),(527,p 0x1320e61e314824418820c2),(526,p 0x1320e61a314824418820c2),(1053,p 0x1ce7162948)] ?_
  decide +kernel

theorem step74606 : Forces 13 101 10 [1,6,0,3,0,4,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step134484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134485⟩, True.intro⟩, step134486⟩, True.intro⟩, step134487⟩, True.intro⟩, step134488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34946 : Forces 13 101 9 [1,6,0,3,0,4,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step74601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74602⟩, True.intro⟩, step74603⟩, True.intro⟩, step74604⟩, True.intro⟩, step74605⟩, True.intro⟩, step74606⟩, True.intro⟩
  decide +kernel

theorem step34947 : Forces 13 101 9 [1,6,0,3,0,4,0,0,8,5,0,2] [] Required := by
  refine priced 10000 [(171,p 0x64c5a862d265524e622394834618830c2),(308,p 0x64c5a862d265324e61e39482c418820c2),(754,p 0x64c5a862d255320e61e394824418820c2),(85,p 0x64c5a862d254f1ce61a314824418820c2),(189,p 0x64c5a862d254f1ce61a314824318818c2)] ?_
  decide +kernel

theorem step74607 : Forces 13 101 10 [1,6,0,3,0,4,0,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74608 : Forces 13 101 10 [1,6,9,3,0,4,0,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step74609 : Forces 13 101 10 [1,6,0,3,9,4,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step74610 : Forces 13 101 10 [1,6,0,3,0,4,9,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step210754 : Forces 13 101 12 [1,6,0,3,0,4,0,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210755 : Forces 13 101 12 [1,6,11,3,0,4,0,9,0,5,8,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step210756 : Forces 13 101 12 [1,6,0,3,11,4,0,9,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step210757 : Forces 13 101 12 [1,6,0,3,0,4,11,9,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step210758 : Forces 13 101 12 [1,6,0,3,0,4,0,9,11,5,8,2] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step134489 : Forces 13 101 11 [1,6,0,3,0,4,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step210754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210755⟩, True.intro⟩, step210756⟩, True.intro⟩, step210757⟩, True.intro⟩, step210758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74611 : Forces 13 101 10 [1,6,0,3,0,4,0,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step134489
  decide +kernel

theorem step74612 : Forces 13 101 10 [1,6,0,3,0,4,0,0,9,5,8,2] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e394824418820c2),(370,p 0x5d120e61e314824418820c2),(555,p 0x55120e61e314824418820c2),(186,p 0x5511ce61e314824418820c2),(370,p 0x44f1ce61a2948)] ?_
  decide +kernel

theorem step34948 : Forces 13 101 9 [1,6,0,3,0,4,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step74607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74608⟩, True.intro⟩, step74609⟩, True.intro⟩, step74610⟩, step74611⟩, step74612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15554 : Forces 13 101 8 [1,6,0,3,0,4,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step34942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34943⟩, True.intro⟩, step34944⟩, True.intro⟩, step34945⟩, step34946⟩, step34947⟩, True.intro⟩, step34948⟩, True.intro⟩
  decide +kernel

theorem step7149 : Forces 13 101 7 [1,6,0,3,0,4,0,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step15554
  decide +kernel

theorem step7150 : Forces 13 101 7 [1,0,6,3,0,4,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(27,p 0xc98b51965930e622414820a31a3082),(245,p 0xc98b51965528e62241481ca31a3082),(27,p 0xc98b51965528e62241481ca3162882),(924,p 0xc98b51955120e61a314818a3122082),(380,p 0xc98b51545120e60e1882),(218,p 0xc5ac89e39cc)] ?_
  decide +kernel

theorem step7151 : Forces 13 101 7 [1,0,0,3,6,4,0,0,0,5,0,2] [] Required := by
  refine priced 125 [(9,p 0xc98b51965524e610728839079a3082),(1,p 0xc98b5194511ce60e728739048a1082),(5,p 0x3262d46513c739838a1082),(1,p 0x3262d45513c739838a1082)] ?_
  decide +kernel

theorem step15555 : Forces 13 101 8 [1,0,0,3,0,4,6,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step15556 : Forces 13 101 8 [1,7,0,3,0,4,6,0,0,5,0,2] [] Required := by
  refine priced 10000 [(110,p 0x64c5a8cb2620e29062241483c618830c2),(1044,p 0x64c5a8caa4a0e21061e394824418820c2),(165,p 0x64c5a8aa6420e21061e394824418820c2),(219,p 0x64c5a8aa6420e21061e314824418820c2),(550,p 0xc5ac4210)] ?_
  decide +kernel

theorem step15557 : Forces 13 101 8 [1,0,7,3,0,4,6,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 10 ?_
  decide +kernel

theorem step15558 : Forces 13 101 8 [1,0,0,3,7,4,6,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 10 ?_
  decide +kernel

theorem step15559 : Forces 13 101 8 [1,0,0,3,0,4,6,7,0,5,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15560 : Forces 13 101 8 [1,0,0,3,0,4,6,0,7,5,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step34949 : Forces 13 101 9 [1,0,0,3,0,4,6,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step34950 : Forces 13 101 9 [1,8,0,3,0,4,6,0,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34951 : Forces 13 101 9 [1,0,8,3,0,4,6,0,0,5,7,2] [] Required := by
  refine priced 10003 [(101,p 0xcb2620e310626414820a31e3882),(253,p 0xca64a0e21061e394818a3122082),(959,p 0x653250710830f18a4122082),(253,p 0x5d3210710830f18a4122082),(1010,p 0x4210)] ?_
  decide +kernel

theorem step34952 : Forces 13 101 9 [1,0,0,3,8,4,6,0,0,5,7,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step34953 : Forces 13 101 9 [1,0,0,3,0,4,6,8,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step34954 : Forces 13 101 9 [1,0,0,3,0,4,6,0,8,5,7,2] [] Required := by
  refine priced 9998 [(11,p 0x64c41c620c64c29079e3882),(99,p 0x64c41c620c4482906922082),(232,p 0x4c941c420c3c72904922082),(1236,p 0x4c941c420c3c62904922082),(232,p 0x26420e3c629038a1082)] ?_
  decide +kernel

theorem step15561 : Forces 13 101 8 [1,0,0,3,0,4,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step34949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34950⟩, step34951⟩, True.intro⟩, step34952⟩, True.intro⟩, True.intro⟩, step34953⟩, step34954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7152 : Forces 13 101 7 [1,0,0,3,0,4,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step15555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15556⟩, step15557⟩, True.intro⟩, step15558⟩, True.intro⟩, True.intro⟩, step15559⟩, step15560⟩, True.intro⟩, step15561⟩, True.intro⟩
  decide +kernel

theorem step15562 : Forces 13 101 8 [1,0,0,3,0,4,0,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step74613 : Forces 13 101 10 [1,7,0,3,0,4,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74614 : Forces 13 101 10 [1,7,9,3,0,4,0,6,0,5,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step74615 : Forces 13 101 10 [1,7,0,3,9,4,0,6,0,5,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step74616 : Forces 13 101 10 [1,7,0,3,0,4,9,6,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0xc98b51529281a314824418820c2)] ?_
  decide +kernel

theorem step74617 : Forces 13 101 10 [1,7,0,3,0,4,0,6,9,5,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134490 : Forces 13 101 11 [1,7,0,3,0,4,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134491 : Forces 13 101 11 [1,7,10,3,0,4,0,6,0,5,9,2] [] Required := by
  refine priced 10001 [(227,p 0x1929282241cc3462902946),(455,p 0xc94941120e61a2948),(227,p 0xc9494111ce61a2948),(2046,p 0x99294111ce61a2948),(227,p 0x992940f1ce61a2948)] ?_
  decide +kernel

theorem step134492 : Forces 13 101 11 [1,7,0,3,10,4,0,6,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step134493 : Forces 13 101 11 [1,7,0,3,0,4,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step134494 : Forces 13 101 11 [1,7,0,3,0,4,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step74618 : Forces 13 101 10 [1,7,0,3,0,4,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step134490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134491⟩, True.intro⟩, step134492⟩, True.intro⟩, step134493⟩, True.intro⟩, step134494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34955 : Forces 13 101 9 [1,7,0,3,0,4,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step74613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74614⟩, True.intro⟩, step74615⟩, True.intro⟩, step74616⟩, True.intro⟩, step74617⟩, True.intro⟩, step74618⟩, True.intro⟩
  decide +kernel

theorem step15563 : Forces 13 101 8 [1,7,0,3,0,4,0,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step34955
  decide +kernel

theorem step15564 : Forces 13 101 8 [1,0,7,3,0,4,0,6,0,5,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step15565 : Forces 13 101 8 [1,0,0,3,7,4,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step15566 : Forces 13 101 8 [1,0,0,3,0,4,7,6,0,5,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15567 : Forces 13 101 8 [1,0,0,3,0,4,0,6,7,5,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step34956 : Forces 13 101 9 [1,0,0,3,0,4,0,6,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step34957 : Forces 13 101 9 [1,8,0,3,0,4,0,6,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34958 : Forces 13 101 9 [1,0,8,3,0,4,0,6,0,5,7,2] [] Required := by
  refine priced 10000 [(172,p 0xc98941930e622414820a31a3082),(345,p 0xc98941320e622314818a3122082),(345,p 0xc94941120e61e314818a3122082),(690,p 0x5494a0890730d14a4122082)] ?_
  decide +kernel

theorem step34959 : Forces 13 101 9 [1,0,0,3,8,4,0,6,0,5,7,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step34960 : Forces 13 101 9 [1,0,0,3,0,4,8,6,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step34961 : Forces 13 101 9 [1,0,0,3,0,4,0,6,8,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step15568 : Forces 13 101 8 [1,0,0,3,0,4,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step34956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34957⟩, step34958⟩, True.intro⟩, step34959⟩, True.intro⟩, step34960⟩, True.intro⟩, step34961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7153 : Forces 13 101 7 [1,0,0,3,0,4,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step15562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15563⟩, step15564⟩, True.intro⟩, step15565⟩, True.intro⟩, step15566⟩, True.intro⟩, step15567⟩, True.intro⟩, step15568⟩, True.intro⟩
  decide +kernel

theorem step7154 : Forces 13 101 7 [1,0,0,3,0,4,0,0,6,5,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step15569 : Forces 13 101 8 [1,0,0,3,0,4,0,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step15570 : Forces 13 101 8 [1,7,0,3,0,4,0,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15571 : Forces 13 101 8 [1,0,7,3,0,4,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(417,p 0x1955324e61e314818a3122082),(833,p 0x1955320e61e314818a3122082),(417,p 0x9a6890730d14a4122082),(416,p 0x2239ce)] ?_
  decide +kernel

theorem step15572 : Forces 13 101 8 [1,0,0,3,7,4,0,0,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step15573 : Forces 13 101 8 [1,0,0,3,0,4,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step74619 : Forces 13 101 10 [1,0,0,3,0,4,0,7,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step303335 : Forces 13 101 13 [1,9,0,3,0,4,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303336 : Forces 13 101 13 [1,9,12,3,0,4,0,7,0,5,6,2] [] Required := by
  refine priced 10000 [(196,p 0x1931282641cc3c62903146),(196,p 0xc98941320e61a3148),(196,p 0xc94941120e61a3148),(1765,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step418195 : Forces 13 101 15 [1,9,0,3,12,4,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418196 : Forces 13 101 15 [1,9,14,3,12,4,0,7,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step449905 : Forces 13 101 18 [1,9,0,3,12,4,14,7,0,5,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449906 : Forces 13 101 18 [1,9,17,3,12,4,14,7,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step449907 : Forces 13 101 18 [1,9,0,3,12,4,14,7,17,5,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step446638 : Forces 13 101 17 [1,9,0,3,12,4,14,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step449905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438470 : Forces 13 101 16 [1,9,0,3,12,4,14,7,0,5,6,2] [] Required := by
  refine advance 4 6 ?_ step446638
  decide +kernel

theorem step418197 : Forces 13 101 15 [1,9,0,3,12,4,14,7,0,5,6,2] [] Required := by
  refine advance 3 5 ?_ step438470
  decide +kernel

theorem step418198 : Forces 13 101 15 [1,9,0,3,12,4,0,7,14,5,6,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step376991 : Forces 13 101 14 [1,9,0,3,12,4,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step418195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418197⟩, True.intro⟩, step418198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303337 : Forces 13 101 13 [1,9,0,3,12,4,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step376991
  decide +kernel

theorem step418199 : Forces 13 101 15 [1,9,0,3,0,4,12,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418200 : Forces 13 101 15 [1,9,14,3,0,4,12,7,0,5,6,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step438471 : Forces 13 101 16 [1,9,0,3,14,4,12,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438472 : Forces 13 101 16 [1,9,15,3,14,4,12,7,0,5,6,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step438473 : Forces 13 101 16 [1,9,0,3,14,4,12,7,15,5,6,2] [] Required := by
  refine collision 3 7 7 11 33 ?_
  decide +kernel

theorem step418201 : Forces 13 101 15 [1,9,0,3,14,4,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step438471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418202 : Forces 13 101 15 [1,9,0,3,0,4,12,7,14,5,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step376992 : Forces 13 101 14 [1,9,0,3,0,4,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step418199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418200⟩, True.intro⟩, step418201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303338 : Forces 13 101 13 [1,9,0,3,0,4,12,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step376992
  decide +kernel

theorem step303339 : Forces 13 101 13 [1,9,0,3,0,4,0,7,12,5,6,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step210759 : Forces 13 101 12 [1,9,0,3,0,4,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step303335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303336⟩, True.intro⟩, step303337⟩, True.intro⟩, step303338⟩, True.intro⟩, step303339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134495 : Forces 13 101 11 [1,9,0,3,0,4,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step210759
  decide +kernel

theorem step74620 : Forces 13 101 10 [1,9,0,3,0,4,0,7,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step134495
  decide +kernel

theorem step74621 : Forces 13 101 10 [1,0,9,3,0,4,0,7,0,5,6,2] [] Required := by
  refine priced 10001 [(149,p 0xc98941928e62241481ca31a3082),(523,p 0xc98941324e61e394818a3122082),(895,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step74622 : Forces 13 101 10 [1,0,0,3,9,4,0,7,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step74623 : Forces 13 101 10 [1,0,0,3,0,4,9,7,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step74624 : Forces 13 101 10 [1,0,0,3,0,4,0,7,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step34962 : Forces 13 101 9 [1,0,0,3,0,4,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step74619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74620⟩, step74621⟩, True.intro⟩, step74622⟩, True.intro⟩, step74623⟩, True.intro⟩, step74624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15574 : Forces 13 101 8 [1,0,0,3,0,4,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step34962
  decide +kernel

theorem step15575 : Forces 13 101 8 [1,0,0,3,0,4,0,0,7,5,6,2] [] Required := by
  refine priced 10001 [(182,p 0xcaa49cc4472905922082),(545,p 0xca641cc3c72905922082),(182,p 0x9a641cc3c62904922082),(546,p 0x9a241cc3c62904922082),(272,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step7155 : Forces 13 101 7 [1,0,0,3,0,4,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step15569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15570⟩, step15571⟩, True.intro⟩, step15572⟩, True.intro⟩, step15573⟩, step15574⟩, step15575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2868 : Forces 13 101 6 [1,0,0,3,0,4,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7149⟩, step7150⟩, True.intro⟩, step7151⟩, True.intro⟩, step7152⟩, step7153⟩, step7154⟩, True.intro⟩, step7155⟩, True.intro⟩
  decide +kernel

theorem step7156 : Forces 13 101 7 [1,0,0,3,0,4,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step7157 : Forces 13 101 7 [1,6,0,3,0,4,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7158 : Forces 13 101 7 [1,0,6,3,0,4,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x6595d324e61e394818a3122082),(454,p 0x6594d324e61e314818a3122082),(455,p 0x6574d120e61a314814a3122082),(303,p 0x32aa6890730d14a4122082),(151,p 0x294a2239ce),(455,p 0x4210)] ?_
  decide +kernel

theorem step7159 : Forces 13 101 7 [1,0,0,3,6,4,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(244,p 0x65965324e610728839079a3082),(20,p 0x65965324e610728739069a3082),(468,p 0x65965324e61072873905962882),(244,p 0x6595d320e61072873905962882),(20,p 0x6594cf1ce60e72873905962882),(447,p 0x65344f1ce60a1082)] ?_
  decide +kernel

end Pure13L101
