import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28007 : Forces 13 101 9 [1,4,0,0,0,6,0,2,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60064 : Forces 13 101 10 [1,4,8,0,0,6,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60065 : Forces 13 101 10 [1,4,8,9,0,6,0,2,0,7,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step112577 : Forces 13 101 11 [1,4,8,0,9,6,0,2,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112578 : Forces 13 101 11 [1,4,8,10,9,6,0,2,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112579 : Forces 13 101 11 [1,4,8,0,9,6,10,2,0,7,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step112580 : Forces 13 101 11 [1,4,8,0,9,6,0,2,10,7,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step112581 : Forces 13 101 11 [1,4,8,0,9,6,0,2,0,7,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step60066 : Forces 13 101 10 [1,4,8,0,9,6,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step112577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112578⟩, True.intro⟩, True.intro⟩, step112579⟩, True.intro⟩, step112580⟩, True.intro⟩, step112581⟩, True.intro⟩
  decide +kernel

theorem step60067 : Forces 13 101 10 [1,4,8,0,0,6,9,2,0,7,0,3] [] Required := by
  refine priced 5 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step60068 : Forces 13 101 10 [1,4,8,0,0,6,0,2,9,7,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e62689041862083102),(104,p 0x3262d4316918b41728e62678e41862083102),(48,p 0x3262d4316918b41728e62278e41862083102),(19,p 0x3262d4316918b41720e62278e41852082902),(200,p 0x3262d4316918b41720e62268c41852082902),(200,p 0x3262d4316918b41520e62268c41852082902),(19,p 0x3262d4316916b41520e62268c41852082902),(19,p 0x3262d4316916b41120e61e68a41852082902),(57,p 0x3262d4316916b41120e61e58a41842082102),(38,p 0x19316a18b49120e61e58a41842082102),(19,p 0xc98b51120e61a58a41842082102),(915,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step60069 : Forces 13 101 10 [1,4,8,0,0,6,0,2,0,7,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28008 : Forces 13 101 9 [1,4,8,0,0,6,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60065⟩, step60066⟩, True.intro⟩, step60067⟩, True.intro⟩, step60068⟩, True.intro⟩, step60069⟩, True.intro⟩
  decide +kernel

theorem step60070 : Forces 13 101 10 [1,4,0,8,0,6,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60071 : Forces 13 101 10 [1,4,9,8,0,6,0,2,0,7,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60072 : Forces 13 101 10 [1,4,0,8,9,6,0,2,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60073 : Forces 13 101 10 [1,4,0,8,0,6,9,2,0,7,0,3] [] Required := by
  refine priced 10002 [(357,p 0x3262d464c4a05a4e292622414834518828c2),(833,p 0x19316a2a5250252722314824418820c2),(239,p 0x19316a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step60074 : Forces 13 101 10 [1,4,0,8,0,6,0,2,9,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step112582 : Forces 13 101 11 [1,4,0,8,0,6,0,2,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112583 : Forces 13 101 11 [1,4,10,8,0,6,0,2,0,7,9,3] [] Required := by
  refine priced 10000 [(238,p 0x64c4a0a92731120a40c51862883142),(238,p 0x1931282649cc4462903146),(714,p 0xa94941320e61a3148),(477,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step112584 : Forces 13 101 11 [1,4,0,8,10,6,0,2,0,7,9,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step112585 : Forces 13 101 11 [1,4,0,8,0,6,10,2,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112586 : Forces 13 101 11 [1,4,0,8,0,6,0,2,10,7,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60075 : Forces 13 101 10 [1,4,0,8,0,6,0,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step112582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112583⟩, True.intro⟩, step112584⟩, True.intro⟩, step112585⟩, True.intro⟩, step112586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28009 : Forces 13 101 9 [1,4,0,8,0,6,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60071⟩, True.intro⟩, step60072⟩, True.intro⟩, step60073⟩, True.intro⟩, step60074⟩, True.intro⟩, step60075⟩, True.intro⟩
  decide +kernel

theorem step60076 : Forces 13 101 10 [1,4,0,0,8,6,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60077 : Forces 13 101 10 [1,4,9,0,8,6,0,2,0,7,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step60078 : Forces 13 101 10 [1,4,0,9,8,6,0,2,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60079 : Forces 13 101 10 [1,4,0,0,8,6,9,2,0,7,0,3] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e312618929544818840c2),(1334,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step60080 : Forces 13 101 10 [1,4,0,0,8,6,0,2,9,7,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step112587 : Forces 13 101 11 [1,4,0,0,8,6,0,2,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112588 : Forces 13 101 11 [1,4,10,0,8,6,0,2,0,7,9,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step112589 : Forces 13 101 11 [1,4,0,10,8,6,0,2,0,7,9,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112590 : Forces 13 101 11 [1,4,0,0,8,6,10,2,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112591 : Forces 13 101 11 [1,4,0,0,8,6,0,2,10,7,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60081 : Forces 13 101 10 [1,4,0,0,8,6,0,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step112587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112588⟩, step112589⟩, True.intro⟩, True.intro⟩, step112590⟩, True.intro⟩, step112591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28010 : Forces 13 101 9 [1,4,0,0,8,6,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60077⟩, step60078⟩, True.intro⟩, True.intro⟩, step60079⟩, True.intro⟩, step60080⟩, True.intro⟩, step60081⟩, True.intro⟩
  decide +kernel

theorem step28011 : Forces 13 101 9 [1,4,0,0,0,6,8,2,0,7,0,3] [] Required := by
  refine priced 10002 [(383,p 0x64c5a8c98940b49c524c45134518828c2),(43,p 0x64c5a8c98940a49c524c44d2c418820c2),(595,p 0x3262d454a4a04a4e44d24418820c2),(766,p 0x19316a264a503491c318818c2),(766,p 0xb5ac2108)] ?_
  decide +kernel

theorem step28012 : Forces 13 101 9 [1,4,0,0,0,6,0,2,8,7,0,3] [] Required := by
  refine priced 10001 [(347,p 0x64c5a862d231682a51cc4cd34518828c2),(70,p 0x64c5a862d231682a49cc44d34518828c2),(347,p 0x64c5a862d231682a49cc44d2c418820c2),(486,p 0x64c5a862d231682641cc34d2c418820c2)] ?_
  decide +kernel

theorem step60082 : Forces 13 101 10 [1,4,0,0,0,6,0,2,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112592 : Forces 13 101 11 [1,4,9,0,0,6,0,2,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step112593 : Forces 13 101 11 [1,4,9,10,0,6,0,2,0,7,8,3] [] Required := by
  refine priced 10001 [(741,p 0x172d282241cc3462902946),(370,p 0xb94941120e61a2948),(1482,p 0x99294111ce61a2948),(370,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step268093 : Forces 13 101 13 [1,4,9,0,10,6,0,2,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step268094 : Forces 13 101 13 [1,4,9,12,10,6,0,2,0,7,8,3] [] Required := by
  refine priced 8 [(1,p 0x1729282241cc),(1,p 0x1525282241cc)] ?_
  decide +kernel

theorem step268095 : Forces 13 101 13 [1,4,9,0,10,6,12,2,0,7,8,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step268096 : Forces 13 101 13 [1,4,9,0,10,6,0,2,12,7,8,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step180134 : Forces 13 101 12 [1,4,9,0,10,6,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step268093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268094⟩, True.intro⟩, True.intro⟩, step268095⟩, True.intro⟩, step268096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112594 : Forces 13 101 11 [1,4,9,0,10,6,0,2,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step180134
  decide +kernel

theorem step112595 : Forces 13 101 11 [1,4,9,0,0,6,10,2,0,7,8,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step112596 : Forces 13 101 11 [1,4,9,0,0,6,0,2,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step60083 : Forces 13 101 10 [1,4,9,0,0,6,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step112592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112593⟩, step112594⟩, True.intro⟩, step112595⟩, True.intro⟩, step112596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112597 : Forces 13 101 11 [1,4,0,9,0,6,0,2,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112598 : Forces 13 101 11 [1,4,10,9,0,6,0,2,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step268097 : Forces 13 101 13 [1,4,0,9,10,6,0,2,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268098 : Forces 13 101 13 [1,4,12,9,10,6,0,2,0,7,8,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step268099 : Forces 13 101 13 [1,4,0,9,10,6,12,2,0,7,8,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step268100 : Forces 13 101 13 [1,4,0,9,10,6,0,2,12,7,8,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step180135 : Forces 13 101 12 [1,4,0,9,10,6,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step268097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268099⟩, True.intro⟩, step268100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112599 : Forces 13 101 11 [1,4,0,9,10,6,0,2,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step180135
  decide +kernel

theorem step112600 : Forces 13 101 11 [1,4,0,9,0,6,10,2,0,7,8,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step112601 : Forces 13 101 11 [1,4,0,9,0,6,0,2,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60084 : Forces 13 101 10 [1,4,0,9,0,6,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step112597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112598⟩, True.intro⟩, step112599⟩, True.intro⟩, step112600⟩, True.intro⟩, step112601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60085 : Forces 13 101 10 [1,4,0,0,9,6,0,2,0,7,8,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step60086 : Forces 13 101 10 [1,4,0,0,0,6,9,2,0,7,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60087 : Forces 13 101 10 [1,4,0,0,0,6,0,2,9,7,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28013 : Forces 13 101 9 [1,4,0,0,0,6,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step60082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60083⟩, step60084⟩, step60085⟩, True.intro⟩, step60086⟩, True.intro⟩, step60087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12774 : Forces 13 101 8 [1,4,0,0,0,6,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step28007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28008⟩, step28009⟩, step28010⟩, True.intro⟩, step28011⟩, True.intro⟩, step28012⟩, True.intro⟩, step28013⟩, True.intro⟩
  decide +kernel

theorem step28014 : Forces 13 101 9 [1,4,0,0,0,6,0,2,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60088 : Forces 13 101 10 [1,4,8,0,0,6,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step60089 : Forces 13 101 10 [1,4,8,9,0,6,0,2,0,0,7,3] [] Required := by
  refine priced 10002 [(426,p 0x1964c4a0992731118a40c51852882942),(212,p 0x6572d282641cc3462902946),(1277,p 0x3299294111ce61a2948),(851,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step180136 : Forces 13 101 12 [1,4,8,0,9,6,0,2,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180137 : Forces 13 101 12 [1,4,8,11,9,6,0,2,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step180138 : Forces 13 101 12 [1,4,8,0,9,6,11,2,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step180139 : Forces 13 101 12 [1,4,8,0,9,6,0,2,11,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step408187 : Forces 13 101 15 [1,4,8,0,9,6,0,2,0,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445099 : Forces 13 101 17 [1,4,8,14,9,6,0,2,0,11,7,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445100 : Forces 13 101 17 [1,4,8,14,9,6,16,2,0,11,7,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step445101 : Forces 13 101 17 [1,4,8,14,9,6,0,2,16,11,7,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step433861 : Forces 13 101 16 [1,4,8,14,9,6,0,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step445099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445100⟩, True.intro⟩, step445101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408188 : Forces 13 101 15 [1,4,8,14,9,6,0,2,0,11,7,3] [] Required := by
  refine advance 4 6 ?_ step433861
  decide +kernel

theorem step408189 : Forces 13 101 15 [1,4,8,0,9,6,14,2,0,11,7,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step408190 : Forces 13 101 15 [1,4,8,0,9,6,0,2,14,11,7,3] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step357622 : Forces 13 101 14 [1,4,8,0,9,6,0,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step408187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408188⟩, True.intro⟩, True.intro⟩, step408189⟩, True.intro⟩, step408190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268101 : Forces 13 101 13 [1,4,8,0,9,6,0,2,0,11,7,3] [] Required := by
  refine advance 0 3 ?_ step357622
  decide +kernel

theorem step180140 : Forces 13 101 12 [1,4,8,0,9,6,0,2,0,11,7,3] [] Required := by
  refine advance 1 3 ?_ step268101
  decide +kernel

theorem step112602 : Forces 13 101 11 [1,4,8,0,9,6,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step180136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180137⟩, True.intro⟩, True.intro⟩, step180138⟩, True.intro⟩, step180139⟩, step180140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60090 : Forces 13 101 10 [1,4,8,0,9,6,0,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112602
  decide +kernel

theorem step60091 : Forces 13 101 10 [1,4,8,0,0,6,9,2,0,0,7,3] [] Required := by
  refine priced 10000 [(1143,p 0xca64a5025271a58841842082102),(571,p 0x194c94a06922106),(857,p 0x6532528162108),(1429,p 0x5532528162108),(857,p 0x152529162108)] ?_
  decide +kernel

theorem step60092 : Forces 13 101 10 [1,4,8,0,0,6,0,2,9,0,7,3] [] Required := by
  refine priced 10001 [(714,p 0x19314918a41324e62268c41852082902),(179,p 0x19314918a41324e61a58841842082102),(357,p 0x529420e71a2108),(1250,p 0x529420e7162108),(357,p 0x294a162108)] ?_
  decide +kernel

theorem step180141 : Forces 13 101 12 [1,4,8,0,0,6,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step180142 : Forces 13 101 12 [1,4,8,11,0,6,0,2,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step408191 : Forces 13 101 15 [1,4,8,0,11,6,0,2,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step433862 : Forces 13 101 16 [1,4,8,14,11,6,0,2,0,9,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433863 : Forces 13 101 16 [1,4,8,14,11,6,15,2,0,9,7,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step433864 : Forces 13 101 16 [1,4,8,14,11,6,0,2,15,9,7,3] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step408192 : Forces 13 101 15 [1,4,8,14,11,6,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step433862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433863⟩, True.intro⟩, step433864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408193 : Forces 13 101 15 [1,4,8,0,11,6,14,2,0,9,7,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step408194 : Forces 13 101 15 [1,4,8,0,11,6,0,2,14,9,7,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357623 : Forces 13 101 14 [1,4,8,0,11,6,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step408191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408192⟩, True.intro⟩, True.intro⟩, step408193⟩, True.intro⟩, step408194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268102 : Forces 13 101 13 [1,4,8,0,11,6,0,2,0,9,7,3] [] Required := by
  refine advance 0 3 ?_ step357623
  decide +kernel

theorem step180143 : Forces 13 101 12 [1,4,8,0,11,6,0,2,0,9,7,3] [] Required := by
  refine advance 1 3 ?_ step268102
  decide +kernel

theorem step180144 : Forces 13 101 12 [1,4,8,0,0,6,11,2,0,9,7,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step180145 : Forces 13 101 12 [1,4,8,0,0,6,0,2,11,9,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step112603 : Forces 13 101 11 [1,4,8,0,0,6,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180142⟩, step180143⟩, True.intro⟩, step180144⟩, True.intro⟩, step180145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60093 : Forces 13 101 10 [1,4,8,0,0,6,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step112603
  decide +kernel

theorem step28015 : Forces 13 101 9 [1,4,8,0,0,6,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60089⟩, step60090⟩, True.intro⟩, step60091⟩, True.intro⟩, step60092⟩, step60093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60094 : Forces 13 101 10 [1,4,0,8,0,6,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60095 : Forces 13 101 10 [1,4,9,8,0,6,0,2,0,0,7,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c4a0992731118a40c51862883142),(967,p 0x32a94941320e61a3148),(645,p 0x3299294111ce61a2948),(323,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step60096 : Forces 13 101 10 [1,4,0,8,9,6,0,2,0,0,7,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step268103 : Forces 13 101 13 [1,4,0,8,0,6,9,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268104 : Forces 13 101 13 [1,4,12,8,0,6,9,2,0,0,7,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step268105 : Forces 13 101 13 [1,4,0,8,12,6,9,2,0,0,7,3] [] Required := by
  refine priced 10004 [(556,p 0x659312816938a4984a4a34618830c2),(555,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step268106 : Forces 13 101 13 [1,4,0,8,0,6,9,2,12,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x325a92294822314824418820c2)] ?_
  decide +kernel

theorem step357624 : Forces 13 101 14 [1,4,0,8,0,6,9,2,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357625 : Forces 13 101 14 [1,4,13,8,0,6,9,2,0,12,7,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step357626 : Forces 13 101 14 [1,4,0,8,13,6,9,2,0,12,7,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step357627 : Forces 13 101 14 [1,4,0,8,0,6,9,2,13,12,7,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step268107 : Forces 13 101 13 [1,4,0,8,0,6,9,2,0,12,7,3] [] Required := by
  refine splitGap ?_ step357624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357625⟩, True.intro⟩, step357626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180146 : Forces 13 101 12 [1,4,0,8,0,6,9,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268104⟩, True.intro⟩, step268105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268106⟩, step268107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112604 : Forces 13 101 11 [1,4,0,8,0,6,9,2,0,0,7,3] [] Required := by
  refine advance 6 8 ?_ step180146
  decide +kernel

theorem step60097 : Forces 13 101 10 [1,4,0,8,0,6,9,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112604
  decide +kernel

theorem step268108 : Forces 13 101 13 [1,4,0,8,0,6,0,2,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357628 : Forces 13 101 14 [1,4,12,8,0,6,0,2,9,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step357629 : Forces 13 101 14 [1,4,12,8,13,6,0,2,9,0,7,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step357630 : Forces 13 101 14 [1,4,12,8,0,6,13,2,9,0,7,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step357631 : Forces 13 101 14 [1,4,12,8,0,6,0,2,9,13,7,3] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step268109 : Forces 13 101 13 [1,4,12,8,0,6,0,2,9,0,7,3] [] Required := by
  refine splitGap ?_ step357628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357629⟩, True.intro⟩, step357630⟩, True.intro⟩, True.intro⟩, step357631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268110 : Forces 13 101 13 [1,4,0,8,12,6,0,2,9,0,7,3] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520b94730939441c834618830c2),(445,p 0x64c52462904c939841ca34518828c2),(222,p 0x64c52462904c939841ca2c418820c2)] ?_
  decide +kernel

theorem step268111 : Forces 13 101 13 [1,4,0,8,0,6,12,2,9,0,7,3] [] Required := by
  refine priced 10003 [(440,p 0xc98a48c520628e294626414834618830c2),(109,p 0x32629231482231482c418820c2),(660,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step268112 : Forces 13 101 13 [1,4,0,8,0,6,0,2,9,12,7,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step180147 : Forces 13 101 12 [1,4,0,8,0,6,0,2,9,0,7,3] [] Required := by
  refine splitGap ?_ step268108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268109⟩, True.intro⟩, step268110⟩, True.intro⟩, step268111⟩, True.intro⟩, True.intro⟩, step268112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112605 : Forces 13 101 11 [1,4,0,8,0,6,0,2,9,0,7,3] [] Required := by
  refine advance 7 9 ?_ step180147
  decide +kernel

theorem step60098 : Forces 13 101 10 [1,4,0,8,0,6,0,2,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112605
  decide +kernel

theorem step180148 : Forces 13 101 12 [1,4,0,8,0,6,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180149 : Forces 13 101 12 [1,4,11,8,0,6,0,2,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step180150 : Forces 13 101 12 [1,4,0,8,11,6,0,2,0,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step180151 : Forces 13 101 12 [1,4,0,8,0,6,11,2,0,9,7,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step180152 : Forces 13 101 12 [1,4,0,8,0,6,0,2,11,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112606 : Forces 13 101 11 [1,4,0,8,0,6,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180149⟩, True.intro⟩, step180150⟩, True.intro⟩, step180151⟩, True.intro⟩, step180152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60099 : Forces 13 101 10 [1,4,0,8,0,6,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step112606
  decide +kernel

theorem step28016 : Forces 13 101 9 [1,4,0,8,0,6,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60095⟩, True.intro⟩, step60096⟩, True.intro⟩, step60097⟩, True.intro⟩, step60098⟩, step60099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60100 : Forces 13 101 10 [1,4,0,0,8,6,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60101 : Forces 13 101 10 [1,4,9,0,8,6,0,2,0,0,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step60102 : Forces 13 101 10 [1,4,0,9,8,6,0,2,0,0,7,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step60103 : Forces 13 101 10 [1,4,0,0,8,6,9,2,0,0,7,3] [] Required := by
  refine priced 4998 [(111,p 0x1964c4a0624e312616929344818840c2),(111,p 0x1964c4a0624e292612929134618830c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step60104 : Forces 13 101 10 [1,4,0,0,8,6,0,2,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step180153 : Forces 13 101 12 [1,4,0,0,8,6,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180154 : Forces 13 101 12 [1,4,11,0,8,6,0,2,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180155 : Forces 13 101 12 [1,4,0,11,8,6,0,2,0,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step180156 : Forces 13 101 12 [1,4,0,0,8,6,11,2,0,9,7,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step180157 : Forces 13 101 12 [1,4,0,0,8,6,0,2,11,9,7,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step112607 : Forces 13 101 11 [1,4,0,0,8,6,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180154⟩, step180155⟩, True.intro⟩, True.intro⟩, step180156⟩, True.intro⟩, step180157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60105 : Forces 13 101 10 [1,4,0,0,8,6,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step112607
  decide +kernel

theorem step28017 : Forces 13 101 9 [1,4,0,0,8,6,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60101⟩, step60102⟩, True.intro⟩, True.intro⟩, step60103⟩, True.intro⟩, step60104⟩, step60105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28018 : Forces 13 101 9 [1,4,0,0,0,6,8,2,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step28019 : Forces 13 101 9 [1,4,0,0,0,6,0,2,8,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step60106 : Forces 13 101 10 [1,4,0,0,0,6,0,2,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step180158 : Forces 13 101 12 [1,4,9,0,0,6,0,2,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step180159 : Forces 13 101 12 [1,4,9,11,0,6,0,2,0,8,7,3] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step268113 : Forces 13 101 13 [1,4,9,0,11,6,0,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step268114 : Forces 13 101 13 [1,4,9,12,11,6,0,2,0,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc)] ?_
  decide +kernel

theorem step268115 : Forces 13 101 13 [1,4,9,0,11,6,12,2,0,8,7,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step268116 : Forces 13 101 13 [1,4,9,0,11,6,0,2,12,8,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step180160 : Forces 13 101 12 [1,4,9,0,11,6,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268114⟩, True.intro⟩, True.intro⟩, step268115⟩, True.intro⟩, step268116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180161 : Forces 13 101 12 [1,4,9,0,0,6,11,2,0,8,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step180162 : Forces 13 101 12 [1,4,9,0,0,6,0,2,11,8,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step112608 : Forces 13 101 11 [1,4,9,0,0,6,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step180158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180159⟩, step180160⟩, True.intro⟩, step180161⟩, True.intro⟩, step180162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60107 : Forces 13 101 10 [1,4,9,0,0,6,0,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112608
  decide +kernel

theorem step180163 : Forces 13 101 12 [1,4,0,9,0,6,0,2,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180164 : Forces 13 101 12 [1,4,11,9,0,6,0,2,0,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step268117 : Forces 13 101 13 [1,4,0,9,11,6,0,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268118 : Forces 13 101 13 [1,4,12,9,11,6,0,2,0,8,7,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step268119 : Forces 13 101 13 [1,4,0,9,11,6,12,2,0,8,7,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step268120 : Forces 13 101 13 [1,4,0,9,11,6,0,2,12,8,7,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step180165 : Forces 13 101 12 [1,4,0,9,11,6,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268119⟩, True.intro⟩, step268120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268121 : Forces 13 101 13 [1,4,0,9,0,6,11,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268122 : Forces 13 101 13 [1,4,12,9,0,6,11,2,0,8,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step268123 : Forces 13 101 13 [1,4,0,9,12,6,11,2,0,8,7,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step268124 : Forces 13 101 13 [1,4,0,9,0,6,11,2,12,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step180166 : Forces 13 101 12 [1,4,0,9,0,6,11,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268122⟩, True.intro⟩, step268123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180167 : Forces 13 101 12 [1,4,0,9,0,6,0,2,11,8,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112609 : Forces 13 101 11 [1,4,0,9,0,6,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step180163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180164⟩, True.intro⟩, step180165⟩, True.intro⟩, step180166⟩, True.intro⟩, step180167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60108 : Forces 13 101 10 [1,4,0,9,0,6,0,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112609
  decide +kernel

theorem step60109 : Forces 13 101 10 [1,4,0,0,9,6,0,2,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step60110 : Forces 13 101 10 [1,4,0,0,0,6,9,2,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step60111 : Forces 13 101 10 [1,4,0,0,0,6,0,2,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28020 : Forces 13 101 9 [1,4,0,0,0,6,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step60106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60107⟩, step60108⟩, step60109⟩, True.intro⟩, step60110⟩, True.intro⟩, step60111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12775 : Forces 13 101 8 [1,4,0,0,0,6,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step28014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28015⟩, step28016⟩, step28017⟩, True.intro⟩, step28018⟩, True.intro⟩, step28019⟩, step28020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12776 : Forces 13 101 8 [1,4,0,0,0,0,6,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step12777 : Forces 13 101 8 [1,4,7,0,0,0,6,2,0,0,0,3] [] Required := by
  refine priced 10002 [(455,p 0xcb2c94940a49c8a258a41852082902),(1060,p 0xcb2a92940949c89e58841842082102),(303,p 0x32caa4a502527227922106),(455,p 0x6554c94a06962108),(454,p 0x64a528294a)] ?_
  decide +kernel

theorem step12778 : Forces 13 101 8 [1,4,0,7,0,0,6,2,0,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0xcb2c98940a49c9a241482c518828c2),(222,p 0xcb2a94940949c8a2314824418820c2),(333,p 0xcb2a92940949c89a294824418820c2),(111,p 0x6594c94a089a294824418820c2),(556,p 0x2e5294),(1444,p 0x5ad6)] ?_
  decide +kernel

end Pure13L101
