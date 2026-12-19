import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8116 : Forces 14 118 9 [1,3,0,6,0,0,0,0,0,0,5,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa9a2394834518828c2),(2,p 0xdaaaa689e314824418820c2),(2,p 0x2a9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step8117 : Forces 14 118 9 [1,3,8,6,0,0,0,0,0,0,5,7,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step8118 : Forces 14 118 9 [1,3,0,6,8,0,0,0,0,0,5,7,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step30844 : Forces 14 118 11 [1,3,0,6,0,8,0,0,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step30845 : Forces 14 118 11 [1,3,10,6,0,8,0,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step30846 : Forces 14 118 11 [1,3,0,6,10,8,0,0,0,0,5,7,2] [] Required := by
  refine priced 9997 [(833,p 0x36dae992730839441c834618830c2),(1667,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step30847 : Forces 14 118 11 [1,3,0,6,0,8,10,0,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step57078 : Forces 14 118 12 [1,3,0,6,0,8,0,10,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57079 : Forces 14 118 12 [1,3,11,6,0,8,0,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57080 : Forces 14 118 12 [1,3,0,6,11,8,0,10,0,0,5,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step57081 : Forces 14 118 12 [1,3,0,6,0,8,11,10,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step139066 : Forces 14 118 14 [1,3,0,6,0,8,0,10,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139067 : Forces 14 118 14 [1,3,13,6,0,8,0,10,11,0,5,7,2] [] Required := by
  refine priced 11 [(2,p 0xd94a49120e61a3148),(1,p 0x5294447398314a),(1,p 0x294a)] ?_
  decide +kernel

theorem step139068 : Forces 14 118 14 [1,3,0,6,13,8,0,10,11,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139069 : Forces 14 118 14 [1,3,0,6,0,8,13,10,11,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step139070 : Forces 14 118 14 [1,3,0,6,0,8,0,10,11,13,5,7,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step98064 : Forces 14 118 13 [1,3,0,6,0,8,0,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139067⟩, True.intro⟩, step139068⟩, True.intro⟩, step139069⟩, True.intro⟩, True.intro⟩, step139070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57082 : Forces 14 118 12 [1,3,0,6,0,8,0,10,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98064
  decide +kernel

theorem step57083 : Forces 14 118 12 [1,3,0,6,0,8,0,10,0,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step30848 : Forces 14 118 11 [1,3,0,6,0,8,0,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57079⟩, True.intro⟩, step57080⟩, True.intro⟩, step57081⟩, True.intro⟩, step57082⟩, step57083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57084 : Forces 14 118 12 [1,3,0,6,0,8,0,0,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57085 : Forces 14 118 12 [1,3,11,6,0,8,0,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57086 : Forces 14 118 12 [1,3,0,6,11,8,0,0,10,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730739439c834518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step57087 : Forces 14 118 12 [1,3,0,6,0,8,11,0,10,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step139071 : Forces 14 118 14 [1,3,0,6,0,8,0,11,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139072 : Forces 14 118 14 [1,3,13,6,0,8,0,11,10,0,5,7,2] [] Required := by
  refine priced 11 [(2,p 0xd94a49120e61a3148),(1,p 0x5294447398314a),(1,p 0x294a)] ?_
  decide +kernel

theorem step139073 : Forces 14 118 14 [1,3,0,6,13,8,0,11,10,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139074 : Forces 14 118 14 [1,3,0,6,0,8,13,11,10,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step139075 : Forces 14 118 14 [1,3,0,6,0,8,0,11,10,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98065 : Forces 14 118 13 [1,3,0,6,0,8,0,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139072⟩, True.intro⟩, step139073⟩, True.intro⟩, step139074⟩, True.intro⟩, True.intro⟩, step139075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57088 : Forces 14 118 12 [1,3,0,6,0,8,0,11,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98065
  decide +kernel

theorem step57089 : Forces 14 118 12 [1,3,0,6,0,8,0,0,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step30849 : Forces 14 118 11 [1,3,0,6,0,8,0,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57085⟩, True.intro⟩, step57086⟩, True.intro⟩, step57087⟩, step57088⟩, True.intro⟩, step57089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30850 : Forces 14 118 11 [1,3,0,6,0,8,0,0,0,10,5,7,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step16707 : Forces 14 118 10 [1,3,0,6,0,8,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step30844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30845⟩, True.intro⟩, step30846⟩, True.intro⟩, step30847⟩, step30848⟩, step30849⟩, step30850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8119 : Forces 14 118 9 [1,3,0,6,0,8,0,0,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16707
  decide +kernel

theorem step30851 : Forces 14 118 11 [1,3,0,6,0,0,8,0,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30852 : Forces 14 118 11 [1,3,10,6,0,0,8,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step30853 : Forces 14 118 11 [1,3,0,6,10,0,8,0,0,0,5,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x36ba64a0e44731431882c418820c2),(1428,p 0x154c8420318c),(1429,p 0x264210)] ?_
  decide +kernel

theorem step30854 : Forces 14 118 11 [1,3,0,6,0,10,8,0,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step57090 : Forces 14 118 12 [1,3,0,6,0,0,8,10,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step57091 : Forces 14 118 12 [1,3,11,6,0,0,8,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139076 : Forces 14 118 14 [1,3,0,6,11,0,8,10,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139077 : Forces 14 118 14 [1,3,13,6,11,0,8,10,0,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step139078 : Forces 14 118 14 [1,3,0,6,11,13,8,10,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5c94a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step175298 : Forces 14 118 16 [1,3,0,6,11,0,8,10,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175299 : Forces 14 118 16 [1,3,15,6,11,0,8,10,13,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step175300 : Forces 14 118 16 [1,3,0,6,11,15,8,10,13,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step175301 : Forces 14 118 16 [1,3,0,6,11,0,8,10,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step164627 : Forces 14 118 15 [1,3,0,6,11,0,8,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175299⟩, True.intro⟩, True.intro⟩, step175300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139079 : Forces 14 118 14 [1,3,0,6,11,0,8,10,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164627
  decide +kernel

theorem step139080 : Forces 14 118 14 [1,3,0,6,11,0,8,10,0,13,5,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98066 : Forces 14 118 13 [1,3,0,6,11,0,8,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139077⟩, True.intro⟩, True.intro⟩, step139078⟩, True.intro⟩, True.intro⟩, step139079⟩, step139080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57092 : Forces 14 118 12 [1,3,0,6,11,0,8,10,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98066
  decide +kernel

theorem step57093 : Forces 14 118 12 [1,3,0,6,0,11,8,10,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step139081 : Forces 14 118 14 [1,3,0,6,0,0,8,10,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step139082 : Forces 14 118 14 [1,3,13,6,0,0,8,10,11,0,5,7,2] [] Required := by
  refine priced 9999 [(593,p 0x6cd5245a904d11ca40a51852882942),(85,p 0x1b2d4916a4133c62902946),(169,p 0xd96a48a52099e3148),(170,p 0x6cb52489e3148),(593,p 0xb52879a2948),(85,p 0x1a294a)] ?_
  decide +kernel

theorem step175302 : Forces 14 118 16 [1,3,0,6,13,0,8,10,11,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175303 : Forces 14 118 16 [1,3,15,6,13,0,8,10,11,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step181777 : Forces 14 118 17 [1,3,0,6,13,15,8,10,11,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181778 : Forces 14 118 17 [1,3,16,6,13,15,8,10,11,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step181779 : Forces 14 118 17 [1,3,0,6,13,15,8,10,11,16,5,7,2] [] Required := by
  refine collision 4 6 9 12 28 ?_
  decide +kernel

theorem step175304 : Forces 14 118 16 [1,3,0,6,13,15,8,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step181777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175305 : Forces 14 118 16 [1,3,0,6,13,0,8,10,11,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step164628 : Forces 14 118 15 [1,3,0,6,13,0,8,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step175302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175303⟩, True.intro⟩, True.intro⟩, step175304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139083 : Forces 14 118 14 [1,3,0,6,13,0,8,10,11,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164628
  decide +kernel

theorem step139084 : Forces 14 118 14 [1,3,0,6,0,13,8,10,11,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step139085 : Forces 14 118 14 [1,3,0,6,0,0,8,10,11,13,5,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98067 : Forces 14 118 13 [1,3,0,6,0,0,8,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139082⟩, True.intro⟩, step139083⟩, step139084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57094 : Forces 14 118 12 [1,3,0,6,0,0,8,10,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98067
  decide +kernel

theorem step57095 : Forces 14 118 12 [1,3,0,6,0,0,8,10,0,11,5,7,2] [] Required := by
  refine priced 8 [(1,p 0xc94940949c89e31482c418820c2),(1,p 0x12948d2c529018c6)] ?_
  decide +kernel

theorem step30855 : Forces 14 118 11 [1,3,0,6,0,0,8,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57091⟩, True.intro⟩, step57092⟩, step57093⟩, True.intro⟩, True.intro⟩, step57094⟩, step57095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57096 : Forces 14 118 12 [1,3,0,6,0,0,8,0,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57097 : Forces 14 118 12 [1,3,11,6,0,0,8,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57098 : Forces 14 118 12 [1,3,0,6,11,0,8,0,10,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731439882c518828c2),(2,p 0x8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step57099 : Forces 14 118 12 [1,3,0,6,0,11,8,0,10,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step139086 : Forces 14 118 14 [1,3,0,6,0,0,8,11,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step139087 : Forces 14 118 14 [1,3,13,6,0,0,8,11,10,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step139088 : Forces 14 118 14 [1,3,0,6,13,0,8,11,10,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139089 : Forces 14 118 14 [1,3,0,6,0,13,8,11,10,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step139090 : Forces 14 118 14 [1,3,0,6,0,0,8,11,10,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step98068 : Forces 14 118 13 [1,3,0,6,0,0,8,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139087⟩, True.intro⟩, step139088⟩, step139089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57100 : Forces 14 118 12 [1,3,0,6,0,0,8,11,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98068
  decide +kernel

theorem step57101 : Forces 14 118 12 [1,3,0,6,0,0,8,0,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30856 : Forces 14 118 11 [1,3,0,6,0,0,8,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57097⟩, True.intro⟩, step57098⟩, step57099⟩, True.intro⟩, step57100⟩, True.intro⟩, step57101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30857 : Forces 14 118 11 [1,3,0,6,0,0,8,0,0,10,5,7,2] [] Required := by
  refine priced 6 [(1,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step16708 : Forces 14 118 10 [1,3,0,6,0,0,8,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step30851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30852⟩, True.intro⟩, step30853⟩, step30854⟩, True.intro⟩, step30855⟩, step30856⟩, step30857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8120 : Forces 14 118 9 [1,3,0,6,0,0,8,0,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16708
  decide +kernel

theorem step30858 : Forces 14 118 11 [1,3,0,6,0,0,0,8,0,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step30859 : Forces 14 118 11 [1,3,10,6,0,0,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57102 : Forces 14 118 12 [1,3,0,6,10,0,0,8,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step57103 : Forces 14 118 12 [1,3,11,6,10,0,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139091 : Forces 14 118 14 [1,3,0,6,10,11,0,8,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139092 : Forces 14 118 14 [1,3,13,6,10,11,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step139093 : Forces 14 118 14 [1,3,0,6,10,11,13,8,0,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139094 : Forces 14 118 14 [1,3,0,6,10,11,0,8,13,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139095 : Forces 14 118 14 [1,3,0,6,10,11,0,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step98069 : Forces 14 118 13 [1,3,0,6,10,11,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139093⟩, True.intro⟩, step139094⟩, step139095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57104 : Forces 14 118 12 [1,3,0,6,10,11,0,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98069
  decide +kernel

theorem step139096 : Forces 14 118 14 [1,3,0,6,10,0,11,8,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139097 : Forces 14 118 14 [1,3,13,6,10,0,11,8,0,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step139098 : Forces 14 118 14 [1,3,0,6,10,13,11,8,0,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b5ca4a04a4e2c518828c2),(2,p 0x2a4a52),(1,p 0x4a52)] ?_
  decide +kernel

theorem step175306 : Forces 14 118 16 [1,3,0,6,10,0,11,8,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175307 : Forces 14 118 16 [1,3,15,6,10,0,11,8,13,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step185343 : Forces 14 118 18 [1,3,0,6,10,15,11,8,13,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185344 : Forces 14 118 18 [1,3,17,6,10,15,11,8,13,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185345 : Forces 14 118 18 [1,3,0,6,10,15,11,8,13,17,5,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step181780 : Forces 14 118 17 [1,3,0,6,10,15,11,8,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step185343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175308 : Forces 14 118 16 [1,3,0,6,10,15,11,8,13,0,5,7,2] [] Required := by
  refine advance 3 5 ?_ step181780
  decide +kernel

theorem step175309 : Forces 14 118 16 [1,3,0,6,10,0,11,8,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step164629 : Forces 14 118 15 [1,3,0,6,10,0,11,8,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175307⟩, True.intro⟩, True.intro⟩, step175308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139099 : Forces 14 118 14 [1,3,0,6,10,0,11,8,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164629
  decide +kernel

theorem step139100 : Forces 14 118 14 [1,3,0,6,10,0,11,8,0,13,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step98070 : Forces 14 118 13 [1,3,0,6,10,0,11,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139097⟩, True.intro⟩, True.intro⟩, step139098⟩, True.intro⟩, True.intro⟩, step139099⟩, step139100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57105 : Forces 14 118 12 [1,3,0,6,10,0,11,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98070
  decide +kernel

theorem step57106 : Forces 14 118 12 [1,3,0,6,10,0,0,8,11,0,5,7,2] [] Required := by
  refine priced 10000 [(741,p 0x1b354916a4134c831439882c518828c2),(370,p 0x1b2d4914a41344731431882c518828c2),(1111,p 0x1e318c)] ?_
  decide +kernel

theorem step57107 : Forces 14 118 12 [1,3,0,6,10,0,0,8,0,11,5,7,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step30860 : Forces 14 118 11 [1,3,0,6,10,0,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57103⟩, True.intro⟩, True.intro⟩, step57104⟩, step57105⟩, True.intro⟩, step57106⟩, step57107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57108 : Forces 14 118 12 [1,3,0,6,0,10,0,8,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57109 : Forces 14 118 12 [1,3,11,6,0,10,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139101 : Forces 14 118 14 [1,3,0,6,11,10,0,8,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139102 : Forces 14 118 14 [1,3,13,6,11,10,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step139103 : Forces 14 118 14 [1,3,0,6,11,10,13,8,0,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139104 : Forces 14 118 14 [1,3,0,6,11,10,0,8,13,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139105 : Forces 14 118 14 [1,3,0,6,11,10,0,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step98071 : Forces 14 118 13 [1,3,0,6,11,10,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139103⟩, True.intro⟩, step139104⟩, step139105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57110 : Forces 14 118 12 [1,3,0,6,11,10,0,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98071
  decide +kernel

theorem step57111 : Forces 14 118 12 [1,3,0,6,0,10,11,8,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step139106 : Forces 14 118 14 [1,3,0,6,0,10,0,8,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139107 : Forces 14 118 14 [1,3,13,6,0,10,0,8,11,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step139108 : Forces 14 118 14 [1,3,0,6,13,10,0,8,11,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139109 : Forces 14 118 14 [1,3,0,6,0,10,13,8,11,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step139110 : Forces 14 118 14 [1,3,0,6,0,10,0,8,11,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98072 : Forces 14 118 13 [1,3,0,6,0,10,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139107⟩, True.intro⟩, step139108⟩, True.intro⟩, step139109⟩, True.intro⟩, True.intro⟩, step139110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57112 : Forces 14 118 12 [1,3,0,6,0,10,0,8,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98072
  decide +kernel

theorem step57113 : Forces 14 118 12 [1,3,0,6,0,10,0,8,0,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step30861 : Forces 14 118 11 [1,3,0,6,0,10,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57109⟩, True.intro⟩, step57110⟩, True.intro⟩, step57111⟩, True.intro⟩, step57112⟩, step57113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57114 : Forces 14 118 12 [1,3,0,6,0,0,10,8,0,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step57115 : Forces 14 118 12 [1,3,11,6,0,0,10,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139111 : Forces 14 118 14 [1,3,0,6,11,0,10,8,0,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139112 : Forces 14 118 14 [1,3,13,6,11,0,10,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step175310 : Forces 14 118 16 [1,3,0,6,11,13,10,8,0,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step175311 : Forces 14 118 16 [1,3,15,6,11,13,10,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step175312 : Forces 14 118 16 [1,3,0,6,11,13,10,8,15,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step181781 : Forces 14 118 17 [1,3,0,6,11,13,10,8,0,15,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step181782 : Forces 14 118 17 [1,3,16,6,11,13,10,8,0,15,5,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step181783 : Forces 14 118 17 [1,3,0,6,11,13,10,8,16,15,5,7,2] [] Required := by
  refine collision 5 8 8 10 31 ?_
  decide +kernel

theorem step175313 : Forces 14 118 16 [1,3,0,6,11,13,10,8,0,15,5,7,2] [] Required := by
  refine splitGap ?_ step181781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164630 : Forces 14 118 15 [1,3,0,6,11,13,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step175310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175312⟩, step175313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139113 : Forces 14 118 14 [1,3,0,6,11,13,10,8,0,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164630
  decide +kernel

theorem step175314 : Forces 14 118 16 [1,3,0,6,11,0,10,8,13,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175315 : Forces 14 118 16 [1,3,15,6,11,0,10,8,13,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step181784 : Forces 14 118 17 [1,3,0,6,11,15,10,8,13,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181785 : Forces 14 118 17 [1,3,16,6,11,15,10,8,13,0,5,7,2] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step181786 : Forces 14 118 17 [1,3,0,6,11,15,10,8,13,16,5,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step175316 : Forces 14 118 16 [1,3,0,6,11,15,10,8,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step181784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175317 : Forces 14 118 16 [1,3,0,6,11,0,10,8,13,15,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step164631 : Forces 14 118 15 [1,3,0,6,11,0,10,8,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step175314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175315⟩, True.intro⟩, True.intro⟩, step175316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139114 : Forces 14 118 14 [1,3,0,6,11,0,10,8,13,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164631
  decide +kernel

theorem step139115 : Forces 14 118 14 [1,3,0,6,11,0,10,8,0,13,5,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98073 : Forces 14 118 13 [1,3,0,6,11,0,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step139111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139112⟩, True.intro⟩, True.intro⟩, step139113⟩, True.intro⟩, True.intro⟩, step139114⟩, step139115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57116 : Forces 14 118 12 [1,3,0,6,11,0,10,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98073
  decide +kernel

theorem step57117 : Forces 14 118 12 [1,3,0,6,0,11,10,8,0,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step139116 : Forces 14 118 14 [1,3,0,6,0,0,10,8,11,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step139117 : Forces 14 118 14 [1,3,13,6,0,0,10,8,11,0,5,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step139118 : Forces 14 118 14 [1,3,0,6,13,0,10,8,11,0,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139119 : Forces 14 118 14 [1,3,0,6,0,13,10,8,11,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step139120 : Forces 14 118 14 [1,3,0,6,0,0,10,8,11,13,5,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step98074 : Forces 14 118 13 [1,3,0,6,0,0,10,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step139116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139117⟩, True.intro⟩, step139118⟩, step139119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57118 : Forces 14 118 12 [1,3,0,6,0,0,10,8,11,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98074
  decide +kernel

theorem step57119 : Forces 14 118 12 [1,3,0,6,0,0,10,8,0,11,5,7,2] [] Required := by
  refine priced 8 [(1,p 0xc94940949c89e31482c418820c2),(1,p 0x12948d2c529018c6)] ?_
  decide +kernel

theorem step30862 : Forces 14 118 11 [1,3,0,6,0,0,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step57114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57115⟩, True.intro⟩, step57116⟩, step57117⟩, True.intro⟩, True.intro⟩, step57118⟩, step57119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57120 : Forces 14 118 12 [1,3,0,6,0,0,0,8,10,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step57121 : Forces 14 118 12 [1,3,11,6,0,0,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step57122 : Forces 14 118 12 [1,3,0,6,11,0,0,8,10,0,5,7,2] [] Required := by
  refine priced 10000 [(741,p 0x1b354916a41344731431882c518828c2),(370,p 0x1b2d4914a41344731431882c518828c2),(3333,p 0x1e318c)] ?_
  decide +kernel

theorem step139121 : Forces 14 118 14 [1,3,0,6,0,11,0,8,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139122 : Forces 14 118 14 [1,3,13,6,0,11,0,8,10,0,5,7,2] [] Required := by
  refine priced 11 [(2,p 0xd94a49120e61a3148),(1,p 0x5294447398314a),(1,p 0x294a)] ?_
  decide +kernel

theorem step175318 : Forces 14 118 16 [1,3,0,6,13,11,0,8,10,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175319 : Forces 14 118 16 [1,3,15,6,13,11,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step181787 : Forces 14 118 17 [1,3,0,6,13,11,15,8,10,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181788 : Forces 14 118 17 [1,3,16,6,13,11,15,8,10,0,5,7,2] [] Required := by
  refine collision 0 4 5 7 26 ?_
  decide +kernel

theorem step181789 : Forces 14 118 17 [1,3,0,6,13,11,15,8,10,16,5,7,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step175320 : Forces 14 118 16 [1,3,0,6,13,11,15,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step181787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175321 : Forces 14 118 16 [1,3,0,6,13,11,0,8,10,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step164632 : Forces 14 118 15 [1,3,0,6,13,11,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step175318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175320⟩, True.intro⟩, True.intro⟩, step175321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139123 : Forces 14 118 14 [1,3,0,6,13,11,0,8,10,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step164632
  decide +kernel

theorem step139124 : Forces 14 118 14 [1,3,0,6,0,11,13,8,10,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step139125 : Forces 14 118 14 [1,3,0,6,0,11,0,8,10,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98075 : Forces 14 118 13 [1,3,0,6,0,11,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139122⟩, True.intro⟩, step139123⟩, True.intro⟩, step139124⟩, True.intro⟩, True.intro⟩, step139125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57123 : Forces 14 118 12 [1,3,0,6,0,11,0,8,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98075
  decide +kernel

theorem step139126 : Forces 14 118 14 [1,3,0,6,0,0,11,8,10,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step139127 : Forces 14 118 14 [1,3,13,6,0,0,11,8,10,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step139128 : Forces 14 118 14 [1,3,0,6,13,0,11,8,10,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139129 : Forces 14 118 14 [1,3,0,6,0,13,11,8,10,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step139130 : Forces 14 118 14 [1,3,0,6,0,0,11,8,10,13,5,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step98076 : Forces 14 118 13 [1,3,0,6,0,0,11,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step139126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139127⟩, True.intro⟩, step139128⟩, step139129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57124 : Forces 14 118 12 [1,3,0,6,0,0,11,8,10,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98076
  decide +kernel

theorem step57125 : Forces 14 118 12 [1,3,0,6,0,0,0,8,10,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step30863 : Forces 14 118 11 [1,3,0,6,0,0,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step57120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57121⟩, True.intro⟩, step57122⟩, step57123⟩, step57124⟩, True.intro⟩, True.intro⟩, step57125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30864 : Forces 14 118 11 [1,3,0,6,0,0,0,8,0,10,5,7,2] [] Required := by
  refine priced 9997 [(270,p 0x1b35282a9a2414834518828c2),(811,p 0x1729282689e31482c418820c2),(270,p 0x1729282689e314824418820c2),(541,p 0x79a294a)] ?_
  decide +kernel

theorem step16709 : Forces 14 118 10 [1,3,0,6,0,0,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step30858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30859⟩, True.intro⟩, step30860⟩, step30861⟩, step30862⟩, True.intro⟩, step30863⟩, step30864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8121 : Forces 14 118 9 [1,3,0,6,0,0,0,8,0,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step16709
  decide +kernel

theorem step8122 : Forces 14 118 9 [1,3,0,6,0,0,0,0,8,0,5,7,2] [] Required := by
  refine priced 10002 [(588,p 0x6cd524ba699e39482c518828c2),(588,p 0x6cb5249a689a314824418820c2),(197,p 0x5ca5249a279a294824418820c2),(1764,p 0x2279a294a)] ?_
  decide +kernel

theorem step8123 : Forces 14 118 9 [1,3,0,6,0,0,0,0,0,8,5,7,2] [] Required := by
  refine priced 10000 [(667,p 0x36baa89e39482c518828c2),(666,p 0x2aaa689e314824418820c2),(667,p 0x44739c294a)] ?_
  decide +kernel

theorem step3416 : Forces 14 118 8 [1,3,0,6,0,0,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step8116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8117⟩, True.intro⟩, step8118⟩, step8119⟩, step8120⟩, step8121⟩, step8122⟩, step8123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3417 : Forces 14 118 8 [1,3,0,0,6,0,0,0,0,0,5,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6baa990628f34518828c2),(2,p 0x6cd62cdaaaa688e628d24418820c2),(2,p 0x6cd62caa69a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3418 : Forces 14 118 8 [1,3,7,0,6,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 9999 [(333,p 0x366b166db5d54c831478c41852082902),(667,p 0x366b166d755344831468a41852082902),(333,p 0x366b165d34d13c63142108),(1000,p 0xd630aa689e318c)] ?_
  decide +kernel

theorem step3419 : Forces 14 118 8 [1,3,0,7,6,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(92,p 0x366b166db5d54c9314418834618830c2),(642,p 0x366b166db5d54c8314398834518828c2),(275,p 0x366b166d755344831439882c518828c2),(92,p 0x358c2689e318c),(92,p 0xd6309a239ce),(91,p 0x358c2239ce)] ?_
  decide +kernel

theorem step8124 : Forces 14 118 9 [1,3,0,0,6,7,0,0,0,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5d524e610728f34518828c2),(2,p 0x366b166d555320e60e728d24418820c2),(2,p 0x1b358b2a9a688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8125 : Forces 14 118 9 [1,3,8,0,6,7,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(196,p 0x1b358b36daea92730939478c41862083102),(392,p 0x1b358b36daea92730839478c41852082902),(196,p 0x1b358b36caea92730839478c41852082902),(66,p 0x1b358b2e9a688e73073942108),(326,p 0xd9ac5974d34473982108),(66,p 0xd9ac5974d14473982108),(131,p 0x366b165d344739c2108),(392,p 0x366b1655344739c2108)] ?_
  decide +kernel

theorem step8126 : Forces 14 118 9 [1,3,0,8,6,7,0,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b358b36daea92730839441c834618830c2),(645,p 0x1b358b36daea92730839439c834518828c2),(162,p 0x1b358b36baa992730839439c834518828c2),(322,p 0x358c2239ce),(162,p 0xc6304210)] ?_
  decide +kernel

theorem step8127 : Forces 14 118 9 [1,3,0,0,6,7,8,0,0,0,5,0,2] [] Required := by
  refine priced 4999 [(225,p 0x1b358b36dae520e25061282913c618830c2),(16,p 0x1b358b36daa4a0e210610828f34618830c2),(161,p 0xd9ac59b5d3250710830d1c318818c2),(16,p 0x6cd62cdaa990838b1c318818c2),(434,p 0x6cd62cbaa990838b1c318818c2),(16,p 0x6cd62cba6890838b1c318818c2)] ?_
  decide +kernel

theorem step16710 : Forces 14 118 10 [1,3,0,0,6,7,0,8,0,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e610728f34518828c2),(2,p 0x1b358b36a94941320e60e728d24418820c2),(2,p 0xd9ac5954c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16711 : Forces 14 118 10 [1,3,9,0,6,7,0,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step16712 : Forces 14 118 10 [1,3,0,9,6,7,0,8,0,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(454,p 0xd9ac59b64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step16713 : Forces 14 118 10 [1,3,0,0,6,7,9,8,0,0,5,0,2] [] Required := by
  refine priced 10000 [(593,p 0x6cd62cdb65a50252712930f2c518828c2),(85,p 0x6cd62cdae5a50252712930d2c418820c2),(169,p 0x6cd62cdae5250252712930d24418820c2),(170,p 0x366b166d7252812938d24418820c2),(169,p 0x1b358b2e992940b24318818c2),(424,p 0x1b358b2e992940b1c318818c2),(85,p 0xd9ac59325281218c6)] ?_
  decide +kernel

theorem step16714 : Forces 14 118 10 [1,3,0,0,6,7,0,8,9,0,5,0,2] [] Required := by
  refine priced 5002 [(230,p 0xd9ac59b35491aa41728e612729134618830c2),(115,p 0xd9ac59b354918a41324e612728f34618830c2),(172,p 0xd9ac58a52888e73091c318818c2),(115,p 0x366b16294a0e73891c318818c2)] ?_
  decide +kernel

theorem step16715 : Forces 14 118 10 [1,3,0,0,6,7,0,8,0,9,5,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac58d628b96941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step16716 : Forces 14 118 10 [1,3,0,0,6,7,0,8,0,0,5,9,2] [] Required := by
  refine priced 10004 [(538,p 0x36d9a941524e612729134618830c2),(215,p 0x36a9294111ce60e728d1c318818c2),(860,p 0x174c94a088e730b1c318818c2),(107,p 0x1725290e73891c318818c2)] ?_
  decide +kernel

theorem step8128 : Forces 14 118 9 [1,3,0,0,6,7,0,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16711⟩, step16712⟩, True.intro⟩, True.intro⟩, step16713⟩, True.intro⟩, step16714⟩, step16715⟩, True.intro⟩, step16716⟩, True.intro⟩
  decide +kernel

theorem step8129 : Forces 14 118 9 [1,3,0,0,6,7,0,0,8,0,5,0,2] [] Required := by
  refine priced 10003 [(333,p 0x1b358b366a926d524e612728f34618830c2),(334,p 0x1b358b366a925d524e612728f34618830c2),(666,p 0x1b358b2e52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step8130 : Forces 14 118 9 [1,3,0,0,6,7,0,0,0,8,5,0,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step8131 : Forces 14 118 9 [1,3,0,0,6,7,0,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step3420 : Forces 14 118 8 [1,3,0,0,6,7,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step8124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8125⟩, step8126⟩, True.intro⟩, True.intro⟩, step8127⟩, step8128⟩, step8129⟩, step8130⟩, True.intro⟩, step8131⟩, True.intro⟩
  decide +kernel

end Pure14L118
