import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37363 : Forces 13 101 9 [1,5,0,0,0,3,0,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78692 : Forces 13 101 10 [1,5,8,0,0,3,0,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78693 : Forces 13 101 10 [1,5,8,9,0,3,0,7,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step138973 : Forces 13 101 11 [1,5,8,0,9,3,0,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138974 : Forces 13 101 11 [1,5,8,10,9,3,0,7,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138975 : Forces 13 101 11 [1,5,8,0,9,3,10,7,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step138976 : Forces 13 101 11 [1,5,8,0,9,3,0,7,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step138977 : Forces 13 101 11 [1,5,8,0,9,3,0,7,0,4,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step78694 : Forces 13 101 10 [1,5,8,0,9,3,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step138973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138974⟩, True.intro⟩, True.intro⟩, step138975⟩, True.intro⟩, step138976⟩, True.intro⟩, step138977⟩, True.intro⟩
  decide +kernel

theorem step78695 : Forces 13 101 10 [1,5,8,0,0,3,9,7,0,4,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step78696 : Forces 13 101 10 [1,5,8,0,0,3,0,7,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step78697 : Forces 13 101 10 [1,5,8,0,0,3,0,7,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step37364 : Forces 13 101 9 [1,5,8,0,0,3,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step78692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78693⟩, step78694⟩, True.intro⟩, step78695⟩, True.intro⟩, step78696⟩, True.intro⟩, step78697⟩, True.intro⟩
  decide +kernel

theorem step78698 : Forces 13 101 10 [1,5,0,8,0,3,0,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78699 : Forces 13 101 10 [1,5,9,8,0,3,0,7,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78700 : Forces 13 101 10 [1,5,0,8,9,3,0,7,0,4,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step138978 : Forces 13 101 11 [1,5,0,8,0,3,9,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138979 : Forces 13 101 11 [1,5,10,8,0,3,9,7,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138980 : Forces 13 101 11 [1,5,0,8,10,3,9,7,0,4,0,2] [] Required := by
  refine priced 10007 [(75,p 0xc98b519312818938a498524a3c718838c2),(149,p 0xc98b519312818938a498524a3c618830c2),(75,p 0xc98b519312814938a498524a3c618830c2),(1791,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step138981 : Forces 13 101 11 [1,5,0,8,0,3,9,7,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138982 : Forces 13 101 11 [1,5,0,8,0,3,9,7,0,4,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78701 : Forces 13 101 10 [1,5,0,8,0,3,9,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step138978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138979⟩, True.intro⟩, step138980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138981⟩, True.intro⟩, step138982⟩, True.intro⟩
  decide +kernel

theorem step78702 : Forces 13 101 10 [1,5,0,8,0,3,0,7,9,4,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138983 : Forces 13 101 11 [1,5,0,8,0,3,0,7,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138984 : Forces 13 101 11 [1,5,10,8,0,3,0,7,0,4,9,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step138985 : Forces 13 101 11 [1,5,0,8,10,3,0,7,0,4,9,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138986 : Forces 13 101 11 [1,5,0,8,0,3,10,7,0,4,9,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138987 : Forces 13 101 11 [1,5,0,8,0,3,0,7,10,4,9,2] [] Required := by
  refine priced 10000 [(769,p 0x1320e61e394824418820c2),(385,p 0x1120e61e394824418820c2),(384,p 0x111ce61a314824418820c2),(385,p 0x2239cc34629020c6)] ?_
  decide +kernel

theorem step78703 : Forces 13 101 10 [1,5,0,8,0,3,0,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step138983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138984⟩, True.intro⟩, step138985⟩, True.intro⟩, step138986⟩, True.intro⟩, step138987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37365 : Forces 13 101 9 [1,5,0,8,0,3,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step78698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78699⟩, True.intro⟩, step78700⟩, True.intro⟩, step78701⟩, True.intro⟩, step78702⟩, True.intro⟩, step78703⟩, True.intro⟩
  decide +kernel

theorem step78704 : Forces 13 101 10 [1,5,0,0,8,3,0,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step138988 : Forces 13 101 11 [1,5,9,0,8,3,0,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138989 : Forces 13 101 11 [1,5,9,10,8,3,0,7,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138990 : Forces 13 101 11 [1,5,9,0,8,3,10,7,0,4,0,2] [] Required := by
  refine priced 10008 [(75,p 0x19316a326250312714930a49488e41872083902),(149,p 0x19316a326250312714930a49488e41862083102),(75,p 0x19316a326250292714930a49488e41862083102),(1791,p 0x3262d45494a03108)] ?_
  decide +kernel

theorem step138991 : Forces 13 101 11 [1,5,9,0,8,3,0,7,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step138992 : Forces 13 101 11 [1,5,9,0,8,3,0,7,0,4,10,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step78705 : Forces 13 101 10 [1,5,9,0,8,3,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step138988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138989⟩, True.intro⟩, True.intro⟩, step138990⟩, True.intro⟩, step138991⟩, True.intro⟩, step138992⟩, True.intro⟩
  decide +kernel

theorem step78706 : Forces 13 101 10 [1,5,0,9,8,3,0,7,0,4,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78707 : Forces 13 101 10 [1,5,0,0,8,3,9,7,0,4,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step78708 : Forces 13 101 10 [1,5,0,0,8,3,0,7,9,4,0,2] [] Required := by
  refine priced 10005 [(541,p 0x3262d4316918b41528e612728f34618830c2),(270,p 0x3262d4316916b41120e60e728d24318818c2),(270,p 0xc98b50c5a488e730d1c318818c2),(270,p 0x64c5a888e730b1c318818c2),(271,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step78709 : Forces 13 101 10 [1,5,0,0,8,3,0,7,0,4,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step37366 : Forces 13 101 9 [1,5,0,0,8,3,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step78704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78705⟩, step78706⟩, True.intro⟩, True.intro⟩, step78707⟩, True.intro⟩, step78708⟩, True.intro⟩, step78709⟩, True.intro⟩
  decide +kernel

theorem step78710 : Forces 13 101 10 [1,5,0,0,0,3,8,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step78711 : Forces 13 101 10 [1,5,9,0,0,3,8,7,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step138993 : Forces 13 101 11 [1,5,0,9,0,3,8,7,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138994 : Forces 13 101 11 [1,5,10,9,0,3,8,7,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step138995 : Forces 13 101 11 [1,5,0,9,10,3,8,7,0,4,0,2] [] Required := by
  refine priced 10007 [(75,p 0xc98b519312818938a498524a3c718838c2),(149,p 0xc98b519312818938a498524a3c618830c2),(75,p 0xc98b519312814938a498524a3c618830c2),(1791,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step138996 : Forces 13 101 11 [1,5,0,9,0,3,8,7,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step380916 : Forces 13 101 14 [1,5,0,9,0,3,8,7,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380917 : Forces 13 101 14 [1,5,13,9,0,3,8,7,0,4,10,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step380918 : Forces 13 101 14 [1,5,0,9,13,3,8,7,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step380919 : Forces 13 101 14 [1,5,0,9,0,3,8,7,13,4,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step308906 : Forces 13 101 13 [1,5,0,9,0,3,8,7,0,4,10,2] [] Required := by
  refine splitGap ?_ step380916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380917⟩, True.intro⟩, step380918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216091 : Forces 13 101 12 [1,5,0,9,0,3,8,7,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step308906
  decide +kernel

theorem step138997 : Forces 13 101 11 [1,5,0,9,0,3,8,7,0,4,10,2] [] Required := by
  refine advance 5 7 ?_ step216091
  decide +kernel

theorem step78712 : Forces 13 101 10 [1,5,0,9,0,3,8,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step138993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138994⟩, True.intro⟩, step138995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138996⟩, True.intro⟩, step138997⟩, True.intro⟩
  decide +kernel

theorem step78713 : Forces 13 101 10 [1,5,0,0,9,3,8,7,0,4,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step78714 : Forces 13 101 10 [1,5,0,0,0,3,8,7,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step78715 : Forces 13 101 10 [1,5,0,0,0,3,8,7,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37367 : Forces 13 101 9 [1,5,0,0,0,3,8,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step78710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78711⟩, step78712⟩, step78713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78714⟩, True.intro⟩, step78715⟩, True.intro⟩
  decide +kernel

theorem step37368 : Forces 13 101 9 [1,5,0,0,0,3,0,7,8,4,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step78716 : Forces 13 101 10 [1,5,0,0,0,3,0,7,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78717 : Forces 13 101 10 [1,5,9,0,0,3,0,7,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step216092 : Forces 13 101 12 [1,5,0,9,0,3,0,7,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216093 : Forces 13 101 12 [1,5,11,9,0,3,0,7,0,4,8,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step216094 : Forces 13 101 12 [1,5,0,9,11,3,0,7,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step216095 : Forces 13 101 12 [1,5,0,9,0,3,11,7,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216096 : Forces 13 101 12 [1,5,0,9,0,3,0,7,11,4,8,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step138998 : Forces 13 101 11 [1,5,0,9,0,3,0,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step216092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216093⟩, True.intro⟩, step216094⟩, True.intro⟩, step216095⟩, True.intro⟩, step216096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78718 : Forces 13 101 10 [1,5,0,9,0,3,0,7,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step138998
  decide +kernel

theorem step78719 : Forces 13 101 10 [1,5,0,0,9,3,0,7,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step78720 : Forces 13 101 10 [1,5,0,0,0,3,9,7,0,4,8,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step78721 : Forces 13 101 10 [1,5,0,0,0,3,0,7,9,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37369 : Forces 13 101 9 [1,5,0,0,0,3,0,7,0,4,8,2] [] Required := by
  refine splitGap ?_ step78716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78717⟩, step78718⟩, step78719⟩, True.intro⟩, step78720⟩, True.intro⟩, step78721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16748 : Forces 13 101 8 [1,5,0,0,0,3,0,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step37363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37364⟩, step37365⟩, step37366⟩, True.intro⟩, step37367⟩, True.intro⟩, step37368⟩, True.intro⟩, step37369⟩, True.intro⟩
  decide +kernel

theorem step37370 : Forces 13 101 9 [1,5,0,0,0,3,0,0,7,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37371 : Forces 13 101 9 [1,5,8,0,0,3,0,0,7,4,0,2] [] Required := by
  refine priced 9999 [(192,p 0x64c5a862d265528e62278c41862083102),(193,p 0x64c5a862d255324e61e68a41842082102),(577,p 0x64c5a862d255320e61e68a41842082102),(192,p 0x64c5a862d255320e61e68841842082102),(769,p 0x325ad44cf1ce61a2108),(192,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step37372 : Forces 13 101 9 [1,5,0,8,0,3,0,0,7,4,0,2] [] Required := by
  refine priced 10000 [(70,p 0x64c5a862d265930e62a51483c718838c2),(194,p 0x64c5a862d265528e622394834518828c2),(53,p 0x64c5a862d255524e61e394824418820c2),(915,p 0x64c5a862d255120e61e314824418820c2),(300,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step37373 : Forces 13 101 9 [1,5,0,0,8,3,0,0,7,4,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step37374 : Forces 13 101 9 [1,5,0,0,0,3,8,0,7,4,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step37375 : Forces 13 101 9 [1,5,0,0,0,3,0,8,7,4,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step37376 : Forces 13 101 9 [1,5,0,0,0,3,0,0,7,4,8,2] [] Required := by
  refine priced 10000 [(833,p 0xaa641cc3cd24418820c2),(834,p 0xaa241cc3cd24318818c2),(416,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step16749 : Forces 13 101 8 [1,5,0,0,0,3,0,0,7,4,0,2] [] Required := by
  refine splitGap ?_ step37370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37371⟩, step37372⟩, step37373⟩, True.intro⟩, step37374⟩, step37375⟩, True.intro⟩, True.intro⟩, step37376⟩, True.intro⟩
  decide +kernel

theorem step37377 : Forces 13 101 9 [1,5,0,0,0,3,0,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37378 : Forces 13 101 9 [1,5,8,0,0,3,0,0,0,4,7,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step138999 : Forces 13 101 11 [1,5,0,8,0,3,0,0,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139000 : Forces 13 101 11 [1,5,10,8,0,3,0,0,0,4,7,2] [] Required := by
  refine priced 10001 [(1429,p 0x194d120e61a3148),(1428,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step139001 : Forces 13 101 11 [1,5,0,8,10,3,0,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139002 : Forces 13 101 11 [1,5,0,8,0,3,10,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step308907 : Forces 13 101 13 [1,5,0,8,0,3,0,10,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308908 : Forces 13 101 13 [1,5,12,8,0,3,0,10,0,4,7,2] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e3148)] ?_
  decide +kernel

theorem step420427 : Forces 13 101 15 [1,5,0,8,12,3,0,10,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420428 : Forces 13 101 15 [1,5,14,8,12,3,0,10,0,4,7,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step447206 : Forces 13 101 17 [1,5,0,8,12,3,14,10,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447207 : Forces 13 101 17 [1,5,16,8,12,3,14,10,0,4,7,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step447208 : Forces 13 101 17 [1,5,0,8,12,3,14,10,16,4,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439431 : Forces 13 101 16 [1,5,0,8,12,3,14,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step447206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420429 : Forces 13 101 15 [1,5,0,8,12,3,14,10,0,4,7,2] [] Required := by
  refine advance 4 6 ?_ step439431
  decide +kernel

theorem step420430 : Forces 13 101 15 [1,5,0,8,12,3,0,10,14,4,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x44839839ca24418820c2),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step380920 : Forces 13 101 14 [1,5,0,8,12,3,0,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step420427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420429⟩, True.intro⟩, step420430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308909 : Forces 13 101 13 [1,5,0,8,12,3,0,10,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step380920
  decide +kernel

theorem step420431 : Forces 13 101 15 [1,5,0,8,0,3,12,10,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420432 : Forces 13 101 15 [1,5,14,8,0,3,12,10,0,4,7,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step420433 : Forces 13 101 15 [1,5,0,8,14,3,12,10,0,4,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step420434 : Forces 13 101 15 [1,5,0,8,0,3,12,10,14,4,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step380921 : Forces 13 101 14 [1,5,0,8,0,3,12,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step420431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420432⟩, True.intro⟩, step420433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308910 : Forces 13 101 13 [1,5,0,8,0,3,12,10,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step380921
  decide +kernel

theorem step308911 : Forces 13 101 13 [1,5,0,8,0,3,0,10,12,4,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step216097 : Forces 13 101 12 [1,5,0,8,0,3,0,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step308907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308908⟩, True.intro⟩, step308909⟩, True.intro⟩, step308910⟩, True.intro⟩, step308911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139003 : Forces 13 101 11 [1,5,0,8,0,3,0,10,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step216097
  decide +kernel

theorem step139004 : Forces 13 101 11 [1,5,0,8,0,3,0,0,10,4,7,2] [] Required := by
  refine priced 16 [(3,p 0x55120e61a314824318818c2),(1,p 0x44f1ce61a314824318818c2)] ?_
  decide +kernel

theorem step78722 : Forces 13 101 10 [1,5,0,8,0,3,0,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step138999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139000⟩, True.intro⟩, step139001⟩, True.intro⟩, step139002⟩, step139003⟩, step139004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37379 : Forces 13 101 9 [1,5,0,8,0,3,0,0,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step78722
  decide +kernel

theorem step37380 : Forces 13 101 9 [1,5,0,0,8,3,0,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step37381 : Forces 13 101 9 [1,5,0,0,0,3,8,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step139005 : Forces 13 101 11 [1,5,0,0,0,3,0,8,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step139006 : Forces 13 101 11 [1,5,10,0,0,3,0,8,0,4,7,2] [] Required := by
  refine priced 10000 [(909,p 0xa9294111ce61a58841842082102),(455,p 0x2a4a504473986922106),(1363,p 0x2a4a503c73986922106),(1364,p 0x12948f1ce61a2108),(454,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step308912 : Forces 13 101 13 [1,5,0,10,0,3,0,8,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308913 : Forces 13 101 13 [1,5,12,10,0,3,0,8,0,4,7,2] [] Required := by
  refine priced 10002 [(1429,p 0xc94941120e61e3148),(1428,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step420435 : Forces 13 101 15 [1,5,0,10,12,3,0,8,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step447209 : Forces 13 101 17 [1,5,14,10,12,3,0,8,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447210 : Forces 13 101 17 [1,5,14,10,12,3,16,8,0,4,7,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step447211 : Forces 13 101 17 [1,5,14,10,12,3,0,8,16,4,7,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step439432 : Forces 13 101 16 [1,5,14,10,12,3,0,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step447209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447210⟩, True.intro⟩, step447211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420436 : Forces 13 101 15 [1,5,14,10,12,3,0,8,0,4,7,2] [] Required := by
  refine advance 4 6 ?_ step439432
  decide +kernel

theorem step420437 : Forces 13 101 15 [1,5,0,10,12,3,14,8,0,4,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step420438 : Forces 13 101 15 [1,5,0,10,12,3,0,8,14,4,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step380922 : Forces 13 101 14 [1,5,0,10,12,3,0,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step420435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420437⟩, True.intro⟩, step420438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308914 : Forces 13 101 13 [1,5,0,10,12,3,0,8,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step380922
  decide +kernel

theorem step420439 : Forces 13 101 15 [1,5,0,10,0,3,12,8,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420440 : Forces 13 101 15 [1,5,14,10,0,3,12,8,0,4,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step447212 : Forces 13 101 17 [1,5,0,10,14,3,12,8,0,4,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450706 : Forces 13 101 19 [1,5,16,10,14,3,12,8,0,4,7,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450707 : Forces 13 101 19 [1,5,16,10,14,3,12,8,18,4,7,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step450001 : Forces 13 101 18 [1,5,16,10,14,3,12,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step450706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447213 : Forces 13 101 17 [1,5,16,10,14,3,12,8,0,4,7,2] [] Required := by
  refine advance 4 6 ?_ step450001
  decide +kernel

theorem step447214 : Forces 13 101 17 [1,5,0,10,14,3,12,8,16,4,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439433 : Forces 13 101 16 [1,5,0,10,14,3,12,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step447212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420441 : Forces 13 101 15 [1,5,0,10,14,3,12,8,0,4,7,2] [] Required := by
  refine advance 5 7 ?_ step439433
  decide +kernel

theorem step420442 : Forces 13 101 15 [1,5,0,10,0,3,12,8,14,4,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step380923 : Forces 13 101 14 [1,5,0,10,0,3,12,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step420439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420440⟩, True.intro⟩, step420441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308915 : Forces 13 101 13 [1,5,0,10,0,3,12,8,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step380923
  decide +kernel

theorem step308916 : Forces 13 101 13 [1,5,0,10,0,3,0,8,12,4,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step216098 : Forces 13 101 12 [1,5,0,10,0,3,0,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step308912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308913⟩, True.intro⟩, step308914⟩, True.intro⟩, step308915⟩, True.intro⟩, step308916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139007 : Forces 13 101 11 [1,5,0,10,0,3,0,8,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step216098
  decide +kernel

theorem step139008 : Forces 13 101 11 [1,5,0,0,10,3,0,8,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139009 : Forces 13 101 11 [1,5,0,0,0,3,10,8,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step139010 : Forces 13 101 11 [1,5,0,0,0,3,0,8,10,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78723 : Forces 13 101 10 [1,5,0,0,0,3,0,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step139005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139006⟩, step139007⟩, step139008⟩, True.intro⟩, step139009⟩, True.intro⟩, step139010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37382 : Forces 13 101 9 [1,5,0,0,0,3,0,8,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step78723
  decide +kernel

theorem step37383 : Forces 13 101 9 [1,5,0,0,0,3,0,0,8,4,7,2] [] Required := by
  refine priced 10000 [(833,p 0xaa641cc3cd24418820c2),(834,p 0xaa241cc3cd24318818c2),(416,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step16750 : Forces 13 101 8 [1,5,0,0,0,3,0,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step37377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37378⟩, step37379⟩, step37380⟩, True.intro⟩, step37381⟩, step37382⟩, step37383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
