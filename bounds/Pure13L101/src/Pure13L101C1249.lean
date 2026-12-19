import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7785 : Forces 13 101 7 [1,0,0,0,0,3,0,5,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step37428 : Forces 13 101 9 [1,6,0,0,0,3,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78782 : Forces 13 101 10 [1,6,8,0,0,3,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78783 : Forces 13 101 10 [1,6,8,9,0,3,0,5,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step139080 : Forces 13 101 11 [1,6,8,0,9,3,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step139081 : Forces 13 101 11 [1,6,8,10,9,3,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step139082 : Forces 13 101 11 [1,6,8,0,9,3,10,5,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step139083 : Forces 13 101 11 [1,6,8,0,9,3,0,5,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step139084 : Forces 13 101 11 [1,6,8,0,9,3,0,5,0,4,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step78784 : Forces 13 101 10 [1,6,8,0,9,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step139080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139081⟩, True.intro⟩, True.intro⟩, step139082⟩, True.intro⟩, step139083⟩, True.intro⟩, step139084⟩, True.intro⟩
  decide +kernel

theorem step78785 : Forces 13 101 10 [1,6,8,0,0,3,9,5,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step78786 : Forces 13 101 10 [1,6,8,0,0,3,0,5,9,4,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step78787 : Forces 13 101 10 [1,6,8,0,0,3,0,5,0,4,9,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step37429 : Forces 13 101 9 [1,6,8,0,0,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step78782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78783⟩, step78784⟩, True.intro⟩, step78785⟩, True.intro⟩, step78786⟩, True.intro⟩, step78787⟩, True.intro⟩
  decide +kernel

theorem step78788 : Forces 13 101 10 [1,6,0,8,0,3,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78789 : Forces 13 101 10 [1,6,9,8,0,3,0,5,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78790 : Forces 13 101 10 [1,6,0,8,9,3,0,5,0,4,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step139085 : Forces 13 101 11 [1,6,0,8,0,3,9,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step139086 : Forces 13 101 11 [1,6,10,8,0,3,9,5,0,4,0,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step139087 : Forces 13 101 11 [1,6,0,8,10,3,9,5,0,4,0,2] [] Required := by
  refine priced 9998 [(833,p 0x64c5a8c94940a49c4a4c24418820c2),(1250,p 0x64c5a8525224318818c2)] ?_
  decide +kernel

theorem step139088 : Forces 13 101 11 [1,6,0,8,0,3,9,5,10,4,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step139089 : Forces 13 101 11 [1,6,0,8,0,3,9,5,0,4,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78791 : Forces 13 101 10 [1,6,0,8,0,3,9,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step139085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139086⟩, True.intro⟩, step139087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139088⟩, True.intro⟩, step139089⟩, True.intro⟩
  decide +kernel

theorem step78792 : Forces 13 101 10 [1,6,0,8,0,3,0,5,9,4,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step139090 : Forces 13 101 11 [1,6,0,8,0,3,0,5,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139091 : Forces 13 101 11 [1,6,10,8,0,3,0,5,0,4,9,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step139092 : Forces 13 101 11 [1,6,0,8,10,3,0,5,0,4,9,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step139093 : Forces 13 101 11 [1,6,0,8,0,3,10,5,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step139094 : Forces 13 101 11 [1,6,0,8,0,3,0,5,10,4,9,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step78793 : Forces 13 101 10 [1,6,0,8,0,3,0,5,0,4,9,2] [] Required := by
  refine splitGap ?_ step139090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139091⟩, True.intro⟩, step139092⟩, True.intro⟩, step139093⟩, True.intro⟩, step139094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37430 : Forces 13 101 9 [1,6,0,8,0,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step78788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78789⟩, True.intro⟩, step78790⟩, True.intro⟩, step78791⟩, True.intro⟩, step78792⟩, True.intro⟩, step78793⟩, True.intro⟩
  decide +kernel

theorem step78794 : Forces 13 101 10 [1,6,0,0,8,3,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step139095 : Forces 13 101 11 [1,6,9,0,8,3,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step139096 : Forces 13 101 11 [1,6,9,10,8,3,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step139097 : Forces 13 101 11 [1,6,9,0,8,3,10,5,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step139098 : Forces 13 101 11 [1,6,9,0,8,3,0,5,10,4,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step139099 : Forces 13 101 11 [1,6,9,0,8,3,0,5,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step78795 : Forces 13 101 10 [1,6,9,0,8,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step139095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139096⟩, True.intro⟩, True.intro⟩, step139097⟩, True.intro⟩, step139098⟩, True.intro⟩, step139099⟩, True.intro⟩
  decide +kernel

theorem step78796 : Forces 13 101 10 [1,6,0,9,8,3,0,5,0,4,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78797 : Forces 13 101 10 [1,6,0,0,8,3,9,5,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step78798 : Forces 13 101 10 [1,6,0,0,8,3,0,5,9,4,0,2] [] Required := by
  refine priced 10005 [(541,p 0x3262d4316918b41528e612728f34618830c2),(270,p 0x3262d4316916b41120e60e728d24318818c2),(270,p 0xc98b50c5a488e730d1c318818c2),(270,p 0x64c5a888e730b1c318818c2),(271,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step78799 : Forces 13 101 10 [1,6,0,0,8,3,0,5,0,4,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step37431 : Forces 13 101 9 [1,6,0,0,8,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step78794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78795⟩, step78796⟩, True.intro⟩, True.intro⟩, step78797⟩, True.intro⟩, step78798⟩, True.intro⟩, step78799⟩, True.intro⟩
  decide +kernel

theorem step78800 : Forces 13 101 10 [1,6,0,0,0,3,8,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step78801 : Forces 13 101 10 [1,6,9,0,0,3,8,5,0,4,0,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step139100 : Forces 13 101 11 [1,6,0,9,0,3,8,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step139101 : Forces 13 101 11 [1,6,10,9,0,3,8,5,0,4,0,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step139102 : Forces 13 101 11 [1,6,0,9,10,3,8,5,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step139103 : Forces 13 101 11 [1,6,0,9,0,3,8,5,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step139104 : Forces 13 101 11 [1,6,0,9,0,3,8,5,0,4,10,2] [] Required := by
  refine collision 5 8 9 12 16 ?_
  decide +kernel

theorem step78802 : Forces 13 101 10 [1,6,0,9,0,3,8,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step139100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139101⟩, True.intro⟩, step139102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139103⟩, True.intro⟩, step139104⟩, True.intro⟩
  decide +kernel

theorem step78803 : Forces 13 101 10 [1,6,0,0,9,3,8,5,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step78804 : Forces 13 101 10 [1,6,0,0,0,3,8,5,9,4,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step78805 : Forces 13 101 10 [1,6,0,0,0,3,8,5,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37432 : Forces 13 101 9 [1,6,0,0,0,3,8,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step78800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78801⟩, step78802⟩, step78803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78804⟩, True.intro⟩, step78805⟩, True.intro⟩
  decide +kernel

theorem step37433 : Forces 13 101 9 [1,6,0,0,0,3,0,5,8,4,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step78806 : Forces 13 101 10 [1,6,0,0,0,3,0,5,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step216137 : Forces 13 101 12 [1,6,9,0,0,3,0,5,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step216138 : Forces 13 101 12 [1,6,9,11,0,3,0,5,0,4,8,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step216139 : Forces 13 101 12 [1,6,9,0,11,3,0,5,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step216140 : Forces 13 101 12 [1,6,9,0,0,3,11,5,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216141 : Forces 13 101 12 [1,6,9,0,0,3,0,5,11,4,8,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step139105 : Forces 13 101 11 [1,6,9,0,0,3,0,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step216137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216138⟩, step216139⟩, True.intro⟩, step216140⟩, True.intro⟩, step216141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78807 : Forces 13 101 10 [1,6,9,0,0,3,0,5,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step139105
  decide +kernel

theorem step216142 : Forces 13 101 12 [1,6,0,9,0,3,0,5,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216143 : Forces 13 101 12 [1,6,11,9,0,3,0,5,0,4,8,2] [] Required := by
  refine priced 10001 [(769,p 0xb94941120e61e3148),(769,p 0xb94941120e61a3148),(770,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step216144 : Forces 13 101 12 [1,6,0,9,11,3,0,5,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step216145 : Forces 13 101 12 [1,6,0,9,0,3,11,5,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216146 : Forces 13 101 12 [1,6,0,9,0,3,0,5,11,4,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139106 : Forces 13 101 11 [1,6,0,9,0,3,0,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step216142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216143⟩, True.intro⟩, step216144⟩, True.intro⟩, step216145⟩, True.intro⟩, step216146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78808 : Forces 13 101 10 [1,6,0,9,0,3,0,5,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step139106
  decide +kernel

theorem step78809 : Forces 13 101 10 [1,6,0,0,9,3,0,5,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step78810 : Forces 13 101 10 [1,6,0,0,0,3,9,5,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step78811 : Forces 13 101 10 [1,6,0,0,0,3,0,5,9,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step37434 : Forces 13 101 9 [1,6,0,0,0,3,0,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step78806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78807⟩, step78808⟩, step78809⟩, True.intro⟩, step78810⟩, True.intro⟩, step78811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16818 : Forces 13 101 8 [1,6,0,0,0,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step37428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37429⟩, step37430⟩, step37431⟩, True.intro⟩, step37432⟩, True.intro⟩, step37433⟩, True.intro⟩, step37434⟩, True.intro⟩
  decide +kernel

theorem step7786 : Forces 13 101 7 [1,6,0,0,0,3,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16818
  decide +kernel

theorem step16819 : Forces 13 101 8 [1,0,6,0,0,3,0,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78812 : Forces 13 101 10 [1,7,6,0,0,3,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78813 : Forces 13 101 10 [1,7,6,9,0,3,0,5,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step139107 : Forces 13 101 11 [1,7,6,0,9,3,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step139108 : Forces 13 101 11 [1,7,6,10,9,3,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step139109 : Forces 13 101 11 [1,7,6,0,9,3,10,5,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step139110 : Forces 13 101 11 [1,7,6,0,9,3,0,5,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step139111 : Forces 13 101 11 [1,7,6,0,9,3,0,5,0,4,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step78814 : Forces 13 101 10 [1,7,6,0,9,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step139107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139108⟩, True.intro⟩, True.intro⟩, step139109⟩, True.intro⟩, step139110⟩, True.intro⟩, step139111⟩, True.intro⟩
  decide +kernel

theorem step78815 : Forces 13 101 10 [1,7,6,0,0,3,9,5,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step78816 : Forces 13 101 10 [1,7,6,0,0,3,0,5,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step78817 : Forces 13 101 10 [1,7,6,0,0,3,0,5,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step37435 : Forces 13 101 9 [1,7,6,0,0,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step78812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78813⟩, step78814⟩, True.intro⟩, step78815⟩, True.intro⟩, step78816⟩, True.intro⟩, step78817⟩, True.intro⟩
  decide +kernel

theorem step16820 : Forces 13 101 8 [1,7,6,0,0,3,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step37435
  decide +kernel

theorem step16821 : Forces 13 101 8 [1,0,6,7,0,3,0,5,0,4,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step37436 : Forces 13 101 9 [1,0,6,0,7,3,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step216147 : Forces 13 101 12 [1,8,6,0,7,3,0,5,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step216148 : Forces 13 101 12 [1,8,6,11,7,3,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step216149 : Forces 13 101 12 [1,8,6,0,7,3,11,5,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step216150 : Forces 13 101 12 [1,8,6,0,7,3,0,5,11,4,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step216151 : Forces 13 101 12 [1,8,6,0,7,3,0,5,0,4,11,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step139112 : Forces 13 101 11 [1,8,6,0,7,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step216147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216148⟩, True.intro⟩, True.intro⟩, step216149⟩, True.intro⟩, step216150⟩, True.intro⟩, step216151⟩, True.intro⟩
  decide +kernel

theorem step78818 : Forces 13 101 10 [1,8,6,0,7,3,0,5,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step139112
  decide +kernel

theorem step37437 : Forces 13 101 9 [1,8,6,0,7,3,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step78818
  decide +kernel

theorem step37438 : Forces 13 101 9 [1,0,6,8,7,3,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step37439 : Forces 13 101 9 [1,0,6,0,7,3,8,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37440 : Forces 13 101 9 [1,0,6,0,7,3,0,5,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step37441 : Forces 13 101 9 [1,0,6,0,7,3,0,5,0,4,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16822 : Forces 13 101 8 [1,0,6,0,7,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step37436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37437⟩, True.intro⟩, step37438⟩, True.intro⟩, True.intro⟩, step37439⟩, True.intro⟩, step37440⟩, True.intro⟩, step37441⟩, True.intro⟩
  decide +kernel

theorem step16823 : Forces 13 101 8 [1,0,6,0,0,3,7,5,0,4,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step16824 : Forces 13 101 8 [1,0,6,0,0,3,0,5,7,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step37442 : Forces 13 101 9 [1,0,6,0,0,3,0,5,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step37443 : Forces 13 101 9 [1,8,6,0,0,3,0,5,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37444 : Forces 13 101 9 [1,0,6,8,0,3,0,5,0,4,7,2] [] Required := by
  refine priced 10000 [(227,p 0xc98941524e622394818a3122082),(909,p 0xc96941120e61e314818a3122082),(171,p 0x1525282241cc18a50e1882),(625,p 0x25292241cc18a50e1882)] ?_
  decide +kernel

theorem step37445 : Forces 13 101 9 [1,0,6,0,8,3,0,5,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step37446 : Forces 13 101 9 [1,0,6,0,0,3,8,5,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step37447 : Forces 13 101 9 [1,0,6,0,0,3,0,5,8,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step16825 : Forces 13 101 8 [1,0,6,0,0,3,0,5,0,4,7,2] [] Required := by
  refine splitGap ?_ step37442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37443⟩, True.intro⟩, step37444⟩, step37445⟩, True.intro⟩, step37446⟩, True.intro⟩, step37447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7787 : Forces 13 101 7 [1,0,6,0,0,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step16819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16820⟩, True.intro⟩, step16821⟩, step16822⟩, True.intro⟩, step16823⟩, True.intro⟩, step16824⟩, True.intro⟩, step16825⟩, True.intro⟩
  decide +kernel

theorem step16826 : Forces 13 101 8 [1,0,0,6,0,3,0,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step78819 : Forces 13 101 10 [1,7,0,6,0,3,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78820 : Forces 13 101 10 [1,7,9,6,0,3,0,5,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78821 : Forces 13 101 10 [1,7,0,6,9,3,0,5,0,4,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78822 : Forces 13 101 10 [1,7,0,6,0,3,9,5,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e292622414834418820c2),(2,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step78823 : Forces 13 101 10 [1,7,0,6,0,3,0,5,9,4,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step139113 : Forces 13 101 11 [1,7,0,6,0,3,0,5,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139114 : Forces 13 101 11 [1,7,10,6,0,3,0,5,0,4,9,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step139115 : Forces 13 101 11 [1,7,0,6,10,3,0,5,0,4,9,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step139116 : Forces 13 101 11 [1,7,0,6,0,3,10,5,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step139117 : Forces 13 101 11 [1,7,0,6,0,3,0,5,10,4,9,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step78824 : Forces 13 101 10 [1,7,0,6,0,3,0,5,0,4,9,2] [] Required := by
  refine splitGap ?_ step139113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139114⟩, True.intro⟩, step139115⟩, True.intro⟩, step139116⟩, True.intro⟩, step139117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37448 : Forces 13 101 9 [1,7,0,6,0,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step78819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78820⟩, True.intro⟩, step78821⟩, True.intro⟩, step78822⟩, True.intro⟩, step78823⟩, True.intro⟩, step78824⟩, True.intro⟩
  decide +kernel

theorem step16827 : Forces 13 101 8 [1,7,0,6,0,3,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step37448
  decide +kernel

theorem step16828 : Forces 13 101 8 [1,0,7,6,0,3,0,5,0,4,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step16829 : Forces 13 101 8 [1,0,0,6,7,3,0,5,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16830 : Forces 13 101 8 [1,0,0,6,0,3,7,5,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16831 : Forces 13 101 8 [1,0,0,6,0,3,0,5,7,4,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step37449 : Forces 13 101 9 [1,0,0,6,0,3,0,5,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step37450 : Forces 13 101 9 [1,8,0,6,0,3,0,5,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37451 : Forces 13 101 9 [1,0,8,6,0,3,0,5,0,4,7,2] [] Required := by
  refine priced 40 [(1,p 0xc98941930e622414820a31a3082),(2,p 0xc94941120e61e314814a3122082),(3,p 0x54a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step37452 : Forces 13 101 9 [1,0,0,6,8,3,0,5,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step37453 : Forces 13 101 9 [1,0,0,6,0,3,8,5,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step37454 : Forces 13 101 9 [1,0,0,6,0,3,0,5,8,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step16832 : Forces 13 101 8 [1,0,0,6,0,3,0,5,0,4,7,2] [] Required := by
  refine splitGap ?_ step37449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37450⟩, step37451⟩, True.intro⟩, step37452⟩, True.intro⟩, step37453⟩, True.intro⟩, step37454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7788 : Forces 13 101 7 [1,0,0,6,0,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step16826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16827⟩, step16828⟩, True.intro⟩, step16829⟩, True.intro⟩, step16830⟩, True.intro⟩, step16831⟩, True.intro⟩, step16832⟩, True.intro⟩
  decide +kernel

theorem step16833 : Forces 13 101 8 [1,0,0,0,6,3,0,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step139118 : Forces 13 101 11 [1,7,0,0,6,3,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step139119 : Forces 13 101 11 [1,7,10,0,6,3,0,5,0,4,0,2] [] Required := by
  refine priced 10003 [(345,p 0x3262d464c4a0a94730a39488c41862083102),(345,p 0x3262d464c4a0a94730939478c41862083102),(172,p 0xc98b51529282241cc20e51a2106)] ?_
  decide +kernel

theorem step139120 : Forces 13 101 11 [1,7,0,10,6,3,0,5,0,4,0,2] [] Required := by
  refine priced 10005 [(680,p 0x3262d464c4a0a94730939441c83c618830c2),(97,p 0x19316a32625044839839ca34618830c2)] ?_
  decide +kernel

theorem step139121 : Forces 13 101 11 [1,7,0,0,6,3,10,5,0,4,0,2] [] Required := by
  refine priced 10008 [(75,p 0x3262d464c4a0624e29261492913c718838c2),(149,p 0x3262d464c4a0624e29261492913c618830c2),(75,p 0x3262d464c4a0524e29261492913c618830c2),(1791,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step139122 : Forces 13 101 11 [1,7,0,0,6,3,0,5,10,4,0,2] [] Required := by
  refine priced 10004 [(732,p 0x3262d4316918b41528e612728f34618830c2),(244,p 0xc98b51120e60e728b1c318818c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step216152 : Forces 13 101 12 [1,7,0,0,6,3,0,5,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step380936 : Forces 13 101 14 [1,7,11,0,6,3,0,5,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380937 : Forces 13 101 14 [1,7,11,13,6,3,0,5,0,4,10,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step380938 : Forces 13 101 14 [1,7,11,0,6,3,13,5,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step380939 : Forces 13 101 14 [1,7,11,0,6,3,0,5,13,4,10,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step308930 : Forces 13 101 13 [1,7,11,0,6,3,0,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step380936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380937⟩, True.intro⟩, True.intro⟩, step380938⟩, True.intro⟩, step380939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216153 : Forces 13 101 12 [1,7,11,0,6,3,0,5,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step308930
  decide +kernel

theorem step216154 : Forces 13 101 12 [1,7,0,11,6,3,0,5,0,4,10,2] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0a94730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step216155 : Forces 13 101 12 [1,7,0,0,6,3,11,5,0,4,10,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step216156 : Forces 13 101 12 [1,7,0,0,6,3,0,5,11,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step139123 : Forces 13 101 11 [1,7,0,0,6,3,0,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step216152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216153⟩, step216154⟩, True.intro⟩, True.intro⟩, step216155⟩, True.intro⟩, step216156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78825 : Forces 13 101 10 [1,7,0,0,6,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step139118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139119⟩, step139120⟩, True.intro⟩, True.intro⟩, step139121⟩, True.intro⟩, step139122⟩, True.intro⟩, step139123⟩, True.intro⟩
  decide +kernel

theorem step37455 : Forces 13 101 9 [1,7,0,0,6,3,0,5,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step78825
  decide +kernel

theorem step16834 : Forces 13 101 8 [1,7,0,0,6,3,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step37455
  decide +kernel

theorem step37456 : Forces 13 101 9 [1,0,7,0,6,3,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step37457 : Forces 13 101 9 [1,8,7,0,6,3,0,5,0,4,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step37458 : Forces 13 101 9 [1,0,7,8,6,3,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step37459 : Forces 13 101 9 [1,0,7,0,6,3,8,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37460 : Forces 13 101 9 [1,0,7,0,6,3,0,5,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step37461 : Forces 13 101 9 [1,0,7,0,6,3,0,5,0,4,8,2] [] Required := by
  refine priced 9999 [(270,p 0xc98941528e61272911c831a3082),(541,p 0xc98941320e610728d1883122082),(405,p 0xa94941120e610728d10830e1882),(1216,p 0xa1082)] ?_
  decide +kernel

theorem step16835 : Forces 13 101 8 [1,0,7,0,6,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step37456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37457⟩, True.intro⟩, step37458⟩, True.intro⟩, True.intro⟩, step37459⟩, True.intro⟩, step37460⟩, True.intro⟩, step37461⟩, True.intro⟩
  decide +kernel

theorem step16836 : Forces 13 101 8 [1,0,0,7,6,3,0,5,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16837 : Forces 13 101 8 [1,0,0,0,6,3,7,5,0,4,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8c98940b49c5a4c25252279a3082),(128,p 0x3262d464c4a05a4e2d262269a3082),(45,p 0x3262d464c4a0524e29261e69a3082),(21,p 0xc98b51931281e6922082),(157,p 0xc98b51931281a4922082),(160,p 0xc98b51929281a4922082),(602,p 0xc98b51729281a4922082),(21,p 0xc98b51729281a48e1882),(157,p 0xc98b51729281a38e1882),(20,p 0xc98b51725281a38e1882),(140,p 0x3262d42d291a38e1882),(206,p 0x3262d425291238e1882)] ?_
  decide +kernel

theorem step16838 : Forces 13 101 8 [1,0,0,0,6,3,0,5,7,4,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step16839 : Forces 13 101 8 [1,0,0,0,6,3,0,5,0,4,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7789 : Forces 13 101 7 [1,0,0,0,6,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step16833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16834⟩, step16835⟩, step16836⟩, True.intro⟩, True.intro⟩, step16837⟩, True.intro⟩, step16838⟩, True.intro⟩, step16839⟩, True.intro⟩
  decide +kernel

theorem step7790 : Forces 13 101 7 [1,0,0,0,0,3,6,5,0,4,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step7791 : Forces 13 101 7 [1,0,0,0,0,3,0,5,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step16840 : Forces 13 101 8 [1,0,0,0,0,3,0,5,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step16841 : Forces 13 101 8 [1,7,0,0,0,3,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step78826 : Forces 13 101 10 [1,0,7,0,0,3,0,5,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78827 : Forces 13 101 10 [1,9,7,0,0,3,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step216157 : Forces 13 101 12 [1,0,7,9,0,3,0,5,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step216158 : Forces 13 101 12 [1,11,7,9,0,3,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step216159 : Forces 13 101 12 [1,0,7,9,11,3,0,5,0,4,6,2] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96730939441c81ce31a3082),(128,p 0x3262505cb39841ca20e41a3082),(45,p 0x32625054a39841ca1ce41a3082),(21,p 0x32625044839841ca1ce4122082),(12,p 0x1931282241cc20e5122082),(145,p 0x1931282241cc1ce5122082),(160,p 0x1929282241cc1ce5122082),(602,p 0x1729282241cc1ce5122082),(178,p 0x1729282241cc1ce50e1882),(20,p 0x1725282241cc1ce50e1882),(140,p 0x2d292241cc1ce50e1882),(66,p 0x12949120e60e1882),(140,p 0x12948f1ce60e1882)] ?_
  decide +kernel

theorem step216160 : Forces 13 101 12 [1,0,7,9,0,3,11,5,0,4,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step216161 : Forces 13 101 12 [1,0,7,9,0,3,0,5,11,4,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step139124 : Forces 13 101 11 [1,0,7,9,0,3,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step216157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216158⟩, True.intro⟩, True.intro⟩, step216159⟩, True.intro⟩, step216160⟩, True.intro⟩, step216161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78828 : Forces 13 101 10 [1,0,7,9,0,3,0,5,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step139124
  decide +kernel

theorem step78829 : Forces 13 101 10 [1,0,7,0,9,3,0,5,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step78830 : Forces 13 101 10 [1,0,7,0,0,3,9,5,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step78831 : Forces 13 101 10 [1,0,7,0,0,3,0,5,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step37462 : Forces 13 101 9 [1,0,7,0,0,3,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step78826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78827⟩, True.intro⟩, step78828⟩, step78829⟩, True.intro⟩, step78830⟩, True.intro⟩, step78831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16842 : Forces 13 101 8 [1,0,7,0,0,3,0,5,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step37462
  decide +kernel

theorem step78832 : Forces 13 101 10 [1,0,0,7,0,3,0,5,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step78833 : Forces 13 101 10 [1,9,0,7,0,3,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step216162 : Forces 13 101 12 [1,0,9,7,0,3,0,5,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step216163 : Forces 13 101 12 [1,11,9,7,0,3,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step216164 : Forces 13 101 12 [1,0,9,7,11,3,0,5,0,4,6,2] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96730939441c81ce31a3082),(128,p 0x3262505cb39841ca20e41a3082),(45,p 0x32625054a39841ca1ce41a3082),(21,p 0x32625044839841ca1ce4122082),(12,p 0x1931282241cc20e5122082),(145,p 0x1931282241cc1ce5122082),(160,p 0x1929282241cc1ce5122082),(602,p 0x1729282241cc1ce5122082),(178,p 0x1729282241cc1ce50e1882),(20,p 0x1725282241cc1ce50e1882),(140,p 0x2d292241cc1ce50e1882),(66,p 0x12949120e60e1882),(140,p 0x12948f1ce60e1882)] ?_
  decide +kernel

theorem step216165 : Forces 13 101 12 [1,0,9,7,0,3,11,5,0,4,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step216166 : Forces 13 101 12 [1,0,9,7,0,3,0,5,11,4,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step139125 : Forces 13 101 11 [1,0,9,7,0,3,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step216162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216163⟩, True.intro⟩, True.intro⟩, step216164⟩, True.intro⟩, step216165⟩, True.intro⟩, step216166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78834 : Forces 13 101 10 [1,0,9,7,0,3,0,5,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step139125
  decide +kernel

theorem step78835 : Forces 13 101 10 [1,0,0,7,9,3,0,5,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step78836 : Forces 13 101 10 [1,0,0,7,0,3,9,5,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step78837 : Forces 13 101 10 [1,0,0,7,0,3,0,5,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step37463 : Forces 13 101 9 [1,0,0,7,0,3,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step78832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78833⟩, step78834⟩, True.intro⟩, step78835⟩, True.intro⟩, step78836⟩, True.intro⟩, step78837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16843 : Forces 13 101 8 [1,0,0,7,0,3,0,5,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step37463
  decide +kernel

theorem step16844 : Forces 13 101 8 [1,0,0,0,7,3,0,5,0,4,6,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step16845 : Forces 13 101 8 [1,0,0,0,0,3,7,5,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step16846 : Forces 13 101 8 [1,0,0,0,0,3,0,5,7,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step7792 : Forces 13 101 7 [1,0,0,0,0,3,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step16840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16841⟩, step16842⟩, step16843⟩, step16844⟩, True.intro⟩, step16845⟩, True.intro⟩, step16846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3040 : Forces 13 101 6 [1,0,0,0,0,3,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step7785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7786⟩, step7787⟩, step7788⟩, step7789⟩, True.intro⟩, step7790⟩, True.intro⟩, step7791⟩, True.intro⟩, step7792⟩, True.intro⟩
  decide +kernel

theorem step3041 : Forces 13 101 6 [1,0,0,0,0,3,0,0,5,4,0,2] [] Required := by
  refine priced 10001 [(263,p 0x19316a18b49954a39899e69a3082),(461,p 0x19316a18b49554939879a4922082),(460,p 0x19316a18b49544739879a4922082),(132,p 0x19316a18b49544739879a48e1882),(131,p 0x19316a18b4933c739879a38e1882),(132,p 0x19316a18b4933c739879238e1882)] ?_
  decide +kernel

end Pure13L101
