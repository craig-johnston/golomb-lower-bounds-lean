import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28197 : Forces 13 101 9 [1,5,0,7,0,4,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step28198 : Forces 13 101 9 [1,5,8,7,0,4,0,2,0,0,0,3] [] Required := by
  refine priced 10003 [(67,p 0x65964c4a0a92731120a40c51862883142),(269,p 0x65964c4a0992730d18a40c51852882942),(738,p 0x1965529282649cc3462902946),(1074,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step28199 : Forces 13 101 9 [1,5,0,7,8,4,0,2,0,0,0,3] [] Required := by
  refine priced 9997 [(500,p 0x65964c4a0b94730939441c834618830c2),(333,p 0x65964c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step28200 : Forces 13 101 9 [1,5,0,7,0,4,8,2,0,0,0,3] [] Required := by
  refine priced 10005 [(455,p 0x65964c4a0524e292622414834518828c2),(909,p 0x32caa525025271e314824418820c2),(454,p 0x2e5294)] ?_
  decide +kernel

theorem step28201 : Forces 13 101 9 [1,5,0,7,0,4,0,2,8,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0x659314918a41524e622394834518828c2),(370,p 0x659314918a41524e62231482c518828c2),(185,p 0x657294914a41324e61a294824418820c2)] ?_
  decide +kernel

theorem step28202 : Forces 13 101 9 [1,5,0,7,0,4,0,2,0,8,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98941528e622414834518828c2),(1,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step60435 : Forces 13 101 10 [1,5,0,7,0,4,0,2,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60436 : Forces 13 101 10 [1,5,9,7,0,4,0,2,0,0,8,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c4a0992731118a40c51862883142),(967,p 0x32a94941320e61a3148),(645,p 0x3299294111ce61a2948),(323,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step60437 : Forces 13 101 10 [1,5,0,7,9,4,0,2,0,0,8,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step60438 : Forces 13 101 10 [1,5,0,7,0,4,9,2,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60439 : Forces 13 101 10 [1,5,0,7,0,4,0,2,9,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step113016 : Forces 13 101 11 [1,5,0,7,0,4,0,2,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113017 : Forces 13 101 11 [1,5,10,7,0,4,0,2,0,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step113018 : Forces 13 101 11 [1,5,0,7,10,4,0,2,0,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step358005 : Forces 13 101 14 [1,5,0,7,0,4,10,2,0,9,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358006 : Forces 13 101 14 [1,5,13,7,0,4,10,2,0,9,8,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step358007 : Forces 13 101 14 [1,5,0,7,13,4,10,2,0,9,8,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step358008 : Forces 13 101 14 [1,5,0,7,0,4,10,2,13,9,8,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step268544 : Forces 13 101 13 [1,5,0,7,0,4,10,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step358005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358006⟩, True.intro⟩, step358007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180650 : Forces 13 101 12 [1,5,0,7,0,4,10,2,0,9,8,3] [] Required := by
  refine advance 6 8 ?_ step268544
  decide +kernel

theorem step113019 : Forces 13 101 11 [1,5,0,7,0,4,10,2,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step180650
  decide +kernel

theorem step113020 : Forces 13 101 11 [1,5,0,7,0,4,0,2,10,9,8,3] [] Required := by
  refine priced 17 [(1,p 0x1324e62239482c518828c2),(1,p 0x1324e62231482c418820c2)] ?_
  decide +kernel

theorem step60440 : Forces 13 101 10 [1,5,0,7,0,4,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step113016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113017⟩, True.intro⟩, step113018⟩, True.intro⟩, step113019⟩, True.intro⟩, step113020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28203 : Forces 13 101 9 [1,5,0,7,0,4,0,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step60435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60436⟩, True.intro⟩, step60437⟩, True.intro⟩, step60438⟩, True.intro⟩, step60439⟩, step60440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12898 : Forces 13 101 8 [1,5,0,7,0,4,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step28197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28198⟩, True.intro⟩, step28199⟩, True.intro⟩, step28200⟩, True.intro⟩, step28201⟩, step28202⟩, step28203⟩, True.intro⟩
  decide +kernel

theorem step28204 : Forces 13 101 9 [1,5,0,0,7,4,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step28205 : Forces 13 101 9 [1,5,8,0,7,4,0,2,0,0,0,3] [] Required := by
  refine priced 9998 [(704,p 0x65964c4a0a94730939488c41862083102),(141,p 0x32ca64a504483982108),(282,p 0x6554c94a039ce),(1549,p 0x2e5294)] ?_
  decide +kernel

theorem step28206 : Forces 13 101 9 [1,5,0,8,7,4,0,2,0,0,0,3] [] Required := by
  refine priced 9997 [(500,p 0x65964c4a0b94730939441c834618830c2),(333,p 0x65964c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step28207 : Forces 13 101 9 [1,5,0,0,7,4,8,2,0,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x65964c4a0624e312618929344818840c2),(29,p 0x65964c4a0624e312612929344818840c2),(86,p 0x65964c4a0624e312612928f3c718838c2),(891,p 0x19659252812938d24418820c2),(431,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step28208 : Forces 13 101 9 [1,5,0,0,7,4,0,2,8,0,0,3] [] Required := by
  refine priced 10000 [(318,p 0x659314918a41528e612729134618830c2),(186,p 0x659314918a41528e612728d34518828c2),(239,p 0x659314918a41524e610728d34518828c2),(185,p 0x659314918a41524e610728d2c418820c2),(213,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step60441 : Forces 13 101 10 [1,5,0,0,7,4,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60442 : Forces 13 101 10 [1,5,9,0,7,4,0,2,0,8,0,3] [] Required := by
  refine priced 68 [(4,p 0x3262d464c4a0a94730939488c41862083102),(1,p 0x3262d464c4a0a92730939468c41852082902),(1,p 0x3262d454a4a089073083942908)] ?_
  decide +kernel

theorem step60443 : Forces 13 101 10 [1,5,0,9,7,4,0,2,0,8,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60444 : Forces 13 101 10 [1,5,0,0,7,4,9,2,0,8,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60445 : Forces 13 101 10 [1,5,0,0,7,4,0,2,9,8,0,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step113021 : Forces 13 101 11 [1,5,0,0,7,4,0,2,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step358009 : Forces 13 101 14 [1,5,10,0,7,4,0,2,0,8,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step358010 : Forces 13 101 14 [1,5,10,13,7,4,0,2,0,8,9,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step358011 : Forces 13 101 14 [1,5,10,0,7,4,13,2,0,8,9,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step358012 : Forces 13 101 14 [1,5,10,0,7,4,0,2,13,8,9,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step268545 : Forces 13 101 13 [1,5,10,0,7,4,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step358009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358010⟩, True.intro⟩, True.intro⟩, step358011⟩, True.intro⟩, step358012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180651 : Forces 13 101 12 [1,5,10,0,7,4,0,2,0,8,9,3] [] Required := by
  refine advance 10 12 ?_ step268545
  decide +kernel

theorem step113022 : Forces 13 101 11 [1,5,10,0,7,4,0,2,0,8,9,3] [] Required := by
  refine advance 4 6 ?_ step180651
  decide +kernel

theorem step113023 : Forces 13 101 11 [1,5,0,10,7,4,0,2,0,8,9,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step113024 : Forces 13 101 11 [1,5,0,0,7,4,10,2,0,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113025 : Forces 13 101 11 [1,5,0,0,7,4,0,2,10,8,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60446 : Forces 13 101 10 [1,5,0,0,7,4,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step113021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113022⟩, step113023⟩, True.intro⟩, True.intro⟩, step113024⟩, True.intro⟩, step113025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28209 : Forces 13 101 9 [1,5,0,0,7,4,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step60441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60442⟩, step60443⟩, True.intro⟩, True.intro⟩, step60444⟩, True.intro⟩, step60445⟩, True.intro⟩, step60446⟩, True.intro⟩
  decide +kernel

theorem step28210 : Forces 13 101 9 [1,5,0,0,7,4,0,2,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step12899 : Forces 13 101 8 [1,5,0,0,7,4,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step28204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28205⟩, step28206⟩, True.intro⟩, True.intro⟩, step28207⟩, True.intro⟩, step28208⟩, step28209⟩, step28210⟩, True.intro⟩
  decide +kernel

theorem step12900 : Forces 13 101 8 [1,5,0,0,0,4,7,2,0,0,0,3] [] Required := by
  refine priced 9 [(1,p 0xcb2a94940a49c4a4c44d24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step12901 : Forces 13 101 8 [1,5,0,0,0,4,0,2,7,0,0,3] [] Required := by
  refine priced 10000 [(106,p 0xcb2629231482a51cc4d134618830c2),(476,p 0xcb2629231482a49cc44d34518828c2),(476,p 0xcb262922d482649cc44d2c418820c2),(53,p 0xcb2529229482649cc34d24418820c2),(106,p 0xc5ac41ce2c91c318818c2)] ?_
  decide +kernel

theorem step28211 : Forces 13 101 9 [1,5,0,0,0,4,0,2,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60447 : Forces 13 101 10 [1,5,8,0,0,4,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60448 : Forces 13 101 10 [1,5,8,9,0,4,0,2,0,7,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60449 : Forces 13 101 10 [1,5,8,0,9,4,0,2,0,7,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step60450 : Forces 13 101 10 [1,5,8,0,0,4,9,2,0,7,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step60451 : Forces 13 101 10 [1,5,8,0,0,4,0,2,9,7,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e62689041862083102),(104,p 0x3262d4316918b41728e62678e41862083102),(48,p 0x3262d4316918b41728e62278e41862083102),(19,p 0x3262d4316918b41720e62278e41852082902),(200,p 0x3262d4316918b41720e62268c41852082902),(200,p 0x3262d4316918b41520e62268c41852082902),(19,p 0x3262d4316916b41520e62268c41852082902),(19,p 0x3262d4316916b41120e61e68a41852082902),(57,p 0x3262d4316916b41120e61e58a41842082102),(38,p 0x19316a18b49120e61e58a41842082102),(19,p 0xc98b51120e61a58a41842082102),(915,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step113026 : Forces 13 101 11 [1,5,8,0,0,4,0,2,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step113027 : Forces 13 101 11 [1,5,8,10,0,4,0,2,0,7,9,3] [] Required := by
  refine priced 5 [(1,p 0x1529282641cc3462902946)] ?_
  decide +kernel

theorem step113028 : Forces 13 101 11 [1,5,8,0,10,4,0,2,0,7,9,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step113029 : Forces 13 101 11 [1,5,8,0,0,4,10,2,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113030 : Forces 13 101 11 [1,5,8,0,0,4,0,2,10,7,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60452 : Forces 13 101 10 [1,5,8,0,0,4,0,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step113026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113027⟩, step113028⟩, True.intro⟩, step113029⟩, True.intro⟩, step113030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28212 : Forces 13 101 9 [1,5,8,0,0,4,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60448⟩, step60449⟩, True.intro⟩, step60450⟩, True.intro⟩, step60451⟩, True.intro⟩, step60452⟩, True.intro⟩
  decide +kernel

theorem step60453 : Forces 13 101 10 [1,5,0,8,0,4,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60454 : Forces 13 101 10 [1,5,9,8,0,4,0,2,0,7,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60455 : Forces 13 101 10 [1,5,0,8,9,4,0,2,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60456 : Forces 13 101 10 [1,5,0,8,0,4,9,2,0,7,0,3] [] Required := by
  refine priced 80 [(3,p 0x3262d464c4a0624e292622414834518828c2),(6,p 0x19316a2a5250252722314824418820c2),(2,p 0xc98b51325281a294824318818c2),(2,p 0x3262d44c94a0294a1c318818c2)] ?_
  decide +kernel

theorem step60457 : Forces 13 101 10 [1,5,0,8,0,4,0,2,9,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step113031 : Forces 13 101 11 [1,5,0,8,0,4,0,2,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113032 : Forces 13 101 11 [1,5,10,8,0,4,0,2,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step113033 : Forces 13 101 11 [1,5,0,8,10,4,0,2,0,7,9,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step113034 : Forces 13 101 11 [1,5,0,8,0,4,10,2,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113035 : Forces 13 101 11 [1,5,0,8,0,4,0,2,10,7,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60458 : Forces 13 101 10 [1,5,0,8,0,4,0,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step113031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113032⟩, True.intro⟩, step113033⟩, True.intro⟩, step113034⟩, True.intro⟩, step113035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28213 : Forces 13 101 9 [1,5,0,8,0,4,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60454⟩, True.intro⟩, step60455⟩, True.intro⟩, step60456⟩, True.intro⟩, step60457⟩, True.intro⟩, step60458⟩, True.intro⟩
  decide +kernel

theorem step60459 : Forces 13 101 10 [1,5,0,0,8,4,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113036 : Forces 13 101 11 [1,5,9,0,8,4,0,2,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step113037 : Forces 13 101 11 [1,5,9,10,8,4,0,2,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step113038 : Forces 13 101 11 [1,5,9,0,8,4,10,2,0,7,0,3] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step113039 : Forces 13 101 11 [1,5,9,0,8,4,0,2,10,7,0,3] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step180652 : Forces 13 101 12 [1,5,9,0,8,4,0,2,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step180653 : Forces 13 101 12 [1,5,9,11,8,4,0,2,0,7,10,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step180654 : Forces 13 101 12 [1,5,9,0,8,4,11,2,0,7,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step180655 : Forces 13 101 12 [1,5,9,0,8,4,0,2,11,7,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step113040 : Forces 13 101 11 [1,5,9,0,8,4,0,2,0,7,10,3] [] Required := by
  refine splitGap ?_ step180652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180653⟩, True.intro⟩, True.intro⟩, step180654⟩, True.intro⟩, step180655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60460 : Forces 13 101 10 [1,5,9,0,8,4,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step113036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113037⟩, True.intro⟩, True.intro⟩, step113038⟩, True.intro⟩, step113039⟩, True.intro⟩, step113040⟩, True.intro⟩
  decide +kernel

theorem step60461 : Forces 13 101 10 [1,5,0,9,8,4,0,2,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60462 : Forces 13 101 10 [1,5,0,0,8,4,9,2,0,7,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60463 : Forces 13 101 10 [1,5,0,0,8,4,0,2,9,7,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step60464 : Forces 13 101 10 [1,5,0,0,8,4,0,2,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step28214 : Forces 13 101 9 [1,5,0,0,8,4,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60460⟩, step60461⟩, True.intro⟩, True.intro⟩, step60462⟩, True.intro⟩, step60463⟩, True.intro⟩, step60464⟩, True.intro⟩
  decide +kernel

theorem step28215 : Forces 13 101 9 [1,5,0,0,0,4,8,2,0,7,0,3] [] Required := by
  refine priced 10002 [(383,p 0x64c5a8c98940b49c524c45134518828c2),(43,p 0x64c5a8c98940a49c524c44d2c418820c2),(595,p 0x3262d454a4a04a4e44d24418820c2),(766,p 0x19316a264a503491c318818c2),(766,p 0xb5ac2108)] ?_
  decide +kernel

theorem step28216 : Forces 13 101 9 [1,5,0,0,0,4,0,2,8,7,0,3] [] Required := by
  refine priced 10001 [(347,p 0x64c5a862d231682a51cc4cd34518828c2),(70,p 0x64c5a862d231682a49cc44d34518828c2),(347,p 0x64c5a862d231682a49cc44d2c418820c2),(486,p 0x64c5a862d231682641cc34d2c418820c2)] ?_
  decide +kernel

theorem step60465 : Forces 13 101 10 [1,5,0,0,0,4,0,2,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60466 : Forces 13 101 10 [1,5,9,0,0,4,0,2,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step113041 : Forces 13 101 11 [1,5,0,9,0,4,0,2,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113042 : Forces 13 101 11 [1,5,10,9,0,4,0,2,0,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113043 : Forces 13 101 11 [1,5,0,9,10,4,0,2,0,7,8,3] [] Required := by
  refine priced 9998 [(417,p 0x64c4a0b94730939441c834618830c2),(416,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step358013 : Forces 13 101 14 [1,5,0,9,0,4,10,2,0,7,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358014 : Forces 13 101 14 [1,5,13,9,0,4,10,2,0,7,8,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358015 : Forces 13 101 14 [1,5,0,9,13,4,10,2,0,7,8,3] [] Required := by
  refine priced 4999 [(357,p 0xc98940c49c524c2c518828c2),(1786,p 0x18c6)] ?_
  decide +kernel

theorem step358016 : Forces 13 101 14 [1,5,0,9,0,4,10,2,13,7,8,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268546 : Forces 13 101 13 [1,5,0,9,0,4,10,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step358013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358014⟩, True.intro⟩, step358015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180656 : Forces 13 101 12 [1,5,0,9,0,4,10,2,0,7,8,3] [] Required := by
  refine advance 6 8 ?_ step268546
  decide +kernel

theorem step113044 : Forces 13 101 11 [1,5,0,9,0,4,10,2,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step180656
  decide +kernel

theorem step113045 : Forces 13 101 11 [1,5,0,9,0,4,0,2,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60467 : Forces 13 101 10 [1,5,0,9,0,4,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step113041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113042⟩, True.intro⟩, step113043⟩, True.intro⟩, step113044⟩, True.intro⟩, step113045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113046 : Forces 13 101 11 [1,5,0,0,9,4,0,2,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113047 : Forces 13 101 11 [1,5,10,0,9,4,0,2,0,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113048 : Forces 13 101 11 [1,5,0,10,9,4,0,2,0,7,8,3] [] Required := by
  refine priced 9998 [(417,p 0x64c4a0b94730939441c834618830c2),(416,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step113049 : Forces 13 101 11 [1,5,0,0,9,4,10,2,0,7,8,3] [] Required := by
  refine priced 9997 [(526,p 0x64c4a0624e29261292913c618830c2),(1053,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step113050 : Forces 13 101 11 [1,5,0,0,9,4,0,2,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step60468 : Forces 13 101 10 [1,5,0,0,9,4,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step113046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113047⟩, step113048⟩, True.intro⟩, True.intro⟩, step113049⟩, True.intro⟩, step113050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60469 : Forces 13 101 10 [1,5,0,0,0,4,9,2,0,7,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60470 : Forces 13 101 10 [1,5,0,0,0,4,0,2,9,7,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28217 : Forces 13 101 9 [1,5,0,0,0,4,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step60465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60466⟩, step60467⟩, step60468⟩, True.intro⟩, step60469⟩, True.intro⟩, step60470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12902 : Forces 13 101 8 [1,5,0,0,0,4,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step28211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28212⟩, step28213⟩, step28214⟩, True.intro⟩, step28215⟩, True.intro⟩, step28216⟩, True.intro⟩, step28217⟩, True.intro⟩
  decide +kernel

end Pure13L101
