import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17232 : Forces 14 118 10 [1,3,0,0,0,0,7,0,0,0,5,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step17233 : Forces 14 118 10 [1,3,9,0,0,0,7,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 10 13 13 ?_
  decide +kernel

theorem step17234 : Forces 14 118 10 [1,3,0,9,0,0,7,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d74c941c89e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step31434 : Forces 14 118 11 [1,3,0,0,9,0,7,0,0,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31435 : Forces 14 118 11 [1,3,10,0,9,0,7,0,0,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31436 : Forces 14 118 11 [1,3,0,10,9,0,7,0,0,0,5,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x36ba64a0e44731431882c418820c2),(1428,p 0x154c8420318c),(1429,p 0x264210)] ?_
  decide +kernel

theorem step31437 : Forces 14 118 11 [1,3,0,0,9,10,7,0,0,0,5,6,2] [] Required := by
  refine priced 9999 [(588,p 0x1b5d3210710830b24318818c2),(588,p 0xdaa890838b24318818c2),(1765,p 0xba6890838b1c318818c2),(2941,p 0x4c84202108)] ?_
  decide +kernel

theorem step31438 : Forces 14 118 11 [1,3,0,0,9,0,7,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x174c94a078c628b1c318818c2),(1666,p 0x5d325280c630b1c318818c2),(3334,p 0xa9294863182108)] ?_
  decide +kernel

theorem step98750 : Forces 14 118 13 [1,3,0,0,9,0,7,0,10,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step98751 : Forces 14 118 13 [1,3,12,0,9,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x2d4a26420e3c63142108),(1,p 0x2d4a1084063182108),(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step165093 : Forces 14 118 15 [1,3,0,12,9,0,7,0,10,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step165094 : Forces 14 118 15 [1,3,14,12,9,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4473143188),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step165095 : Forces 14 118 15 [1,3,0,12,9,14,7,0,10,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step165096 : Forces 14 118 15 [1,3,0,12,9,0,7,14,10,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step165097 : Forces 14 118 15 [1,3,0,12,9,0,7,0,10,14,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139776 : Forces 14 118 14 [1,3,0,12,9,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step165093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165094⟩, True.intro⟩, True.intro⟩, step165095⟩, True.intro⟩, step165096⟩, True.intro⟩, step165097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98752 : Forces 14 118 13 [1,3,0,12,9,0,7,0,10,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139776
  decide +kernel

theorem step165098 : Forces 14 118 15 [1,3,0,0,9,12,7,0,10,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step165099 : Forces 14 118 15 [1,3,14,0,9,12,7,0,10,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step175754 : Forces 14 118 16 [1,3,0,14,9,12,7,0,10,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175755 : Forces 14 118 16 [1,3,15,14,9,12,7,0,10,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step181980 : Forces 14 118 17 [1,3,0,14,9,12,7,15,10,0,5,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181981 : Forces 14 118 17 [1,3,16,14,9,12,7,15,10,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step181982 : Forces 14 118 17 [1,3,0,14,9,12,7,15,10,16,5,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step175756 : Forces 14 118 16 [1,3,0,14,9,12,7,15,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step181980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175757 : Forces 14 118 16 [1,3,0,14,9,12,7,0,10,15,5,6,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step165100 : Forces 14 118 15 [1,3,0,14,9,12,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step175754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175756⟩, True.intro⟩, step175757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165101 : Forces 14 118 15 [1,3,0,0,9,12,7,14,10,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step165102 : Forces 14 118 15 [1,3,0,0,9,12,7,0,10,14,5,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step139777 : Forces 14 118 14 [1,3,0,0,9,12,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step165098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165099⟩, step165100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165101⟩, True.intro⟩, step165102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98753 : Forces 14 118 13 [1,3,0,0,9,12,7,0,10,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139777
  decide +kernel

theorem step165103 : Forces 14 118 15 [1,3,0,0,9,0,7,12,10,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step165104 : Forces 14 118 15 [1,3,14,0,9,0,7,12,10,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142108),(1,p 0x16a5063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step175758 : Forces 14 118 16 [1,3,0,14,9,0,7,12,10,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175759 : Forces 14 118 16 [1,3,15,14,9,0,7,12,10,0,5,6,2] [] Required := by
  refine collision 2 4 6 9 29 ?_
  decide +kernel

theorem step175760 : Forces 14 118 16 [1,3,0,14,9,15,7,12,10,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step175761 : Forces 14 118 16 [1,3,0,14,9,0,7,12,10,15,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x1e398a24318818c2)] ?_
  decide +kernel

theorem step165105 : Forces 14 118 15 [1,3,0,14,9,0,7,12,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step175758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175759⟩, True.intro⟩, True.intro⟩, step175760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165106 : Forces 14 118 15 [1,3,0,0,9,14,7,12,10,0,5,6,2] [] Required := by
  refine priced 10000 [(1667,p 0xc94a48b1c318818c2),(1666,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step165107 : Forces 14 118 15 [1,3,0,0,9,0,7,12,10,14,5,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step139778 : Forces 14 118 14 [1,3,0,0,9,0,7,12,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step165103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165104⟩, step165105⟩, True.intro⟩, step165106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98754 : Forces 14 118 13 [1,3,0,0,9,0,7,12,10,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139778
  decide +kernel

theorem step98755 : Forces 14 118 13 [1,3,0,0,9,0,7,0,10,12,5,6,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step57702 : Forces 14 118 12 [1,3,0,0,9,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step98750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98751⟩, step98752⟩, True.intro⟩, step98753⟩, True.intro⟩, step98754⟩, True.intro⟩, step98755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31439 : Forces 14 118 11 [1,3,0,0,9,0,7,0,10,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57702
  decide +kernel

theorem step31440 : Forces 14 118 11 [1,3,0,0,9,0,7,0,0,10,5,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1b5ca41c890628f2c518828c2),(1429,p 0x154c841c78e628b1c318818c2),(476,p 0x55121070c630b1c318818c2)] ?_
  decide +kernel

theorem step17235 : Forces 14 118 10 [1,3,0,0,9,0,7,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step31434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31435⟩, step31436⟩, True.intro⟩, step31437⟩, True.intro⟩, step31438⟩, step31439⟩, step31440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17236 : Forces 14 118 10 [1,3,0,0,0,9,7,0,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step17237 : Forces 14 118 10 [1,3,0,0,0,0,7,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step31441 : Forces 14 118 11 [1,3,0,0,0,0,7,0,9,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step31442 : Forces 14 118 11 [1,3,10,0,0,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31443 : Forces 14 118 11 [1,3,0,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 33 [(1,p 0x366a9254941c89e31482c518828c2),(2,p 0x365a924c941c89e314824418820c2),(2,p 0x365a924c941c79a294824418820c2),(9,p 0x21081a294a)] ?_
  decide +kernel

theorem step98756 : Forces 14 118 13 [1,3,0,0,10,0,7,0,9,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step98757 : Forces 14 118 13 [1,3,12,0,10,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x2d4a26420e3c63142108),(1,p 0x2d4a1084063182108),(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step165108 : Forces 14 118 15 [1,3,0,12,10,0,7,0,9,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step165109 : Forces 14 118 15 [1,3,14,12,10,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step175762 : Forces 14 118 16 [1,3,0,12,10,14,7,0,9,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175763 : Forces 14 118 16 [1,3,15,12,10,14,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step175764 : Forces 14 118 16 [1,3,0,12,10,14,7,15,9,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step175765 : Forces 14 118 16 [1,3,0,12,10,14,7,0,9,15,5,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step165110 : Forces 14 118 15 [1,3,0,12,10,14,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step175762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175764⟩, True.intro⟩, step175765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175766 : Forces 14 118 16 [1,3,0,12,10,0,7,14,9,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175767 : Forces 14 118 16 [1,3,15,12,10,0,7,14,9,0,5,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step175768 : Forces 14 118 16 [1,3,0,12,10,15,7,14,9,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step175769 : Forces 14 118 16 [1,3,0,12,10,0,7,14,9,15,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step165111 : Forces 14 118 15 [1,3,0,12,10,0,7,14,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step175766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175767⟩, True.intro⟩, True.intro⟩, step175768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165112 : Forces 14 118 15 [1,3,0,12,10,0,7,0,9,14,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139779 : Forces 14 118 14 [1,3,0,12,10,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step165108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165109⟩, True.intro⟩, True.intro⟩, step165110⟩, True.intro⟩, step165111⟩, True.intro⟩, step165112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98758 : Forces 14 118 13 [1,3,0,12,10,0,7,0,9,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139779
  decide +kernel

theorem step165113 : Forces 14 118 15 [1,3,0,0,10,12,7,0,9,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step165114 : Forces 14 118 15 [1,3,14,0,10,12,7,0,9,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step175770 : Forces 14 118 16 [1,3,0,14,10,12,7,0,9,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175771 : Forces 14 118 16 [1,3,15,14,10,12,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step175772 : Forces 14 118 16 [1,3,0,14,10,12,7,15,9,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step175773 : Forces 14 118 16 [1,3,0,14,10,12,7,0,9,15,5,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step165115 : Forces 14 118 15 [1,3,0,14,10,12,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step175770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175772⟩, True.intro⟩, step175773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165116 : Forces 14 118 15 [1,3,0,0,10,12,7,14,9,0,5,6,2] [] Required := by
  refine priced 10000 [(1667,p 0xc94a48b1c318818c2),(1666,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step165117 : Forces 14 118 15 [1,3,0,0,10,12,7,0,9,14,5,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step139780 : Forces 14 118 14 [1,3,0,0,10,12,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step165113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165114⟩, step165115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165116⟩, True.intro⟩, step165117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98759 : Forces 14 118 13 [1,3,0,0,10,12,7,0,9,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139780
  decide +kernel

theorem step165118 : Forces 14 118 15 [1,3,0,0,10,0,7,12,9,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step165119 : Forces 14 118 15 [1,3,14,0,10,0,7,12,9,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x5a943c63142108),(1,p 0x16a5063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step175774 : Forces 14 118 16 [1,3,0,14,10,0,7,12,9,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175775 : Forces 14 118 16 [1,3,15,14,10,0,7,12,9,0,5,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step181983 : Forces 14 118 17 [1,3,0,14,10,15,7,12,9,0,5,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181984 : Forces 14 118 17 [1,3,16,14,10,15,7,12,9,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181985 : Forces 14 118 17 [1,3,0,14,10,15,7,12,9,16,5,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step175776 : Forces 14 118 16 [1,3,0,14,10,15,7,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step181983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175777 : Forces 14 118 16 [1,3,0,14,10,0,7,12,9,15,5,6,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step165120 : Forces 14 118 15 [1,3,0,14,10,0,7,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step175774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175775⟩, True.intro⟩, True.intro⟩, step175776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165121 : Forces 14 118 15 [1,3,0,0,10,14,7,12,9,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step165122 : Forces 14 118 15 [1,3,0,0,10,0,7,12,9,14,5,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step139781 : Forces 14 118 14 [1,3,0,0,10,0,7,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step165118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165119⟩, step165120⟩, True.intro⟩, step165121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98760 : Forces 14 118 13 [1,3,0,0,10,0,7,12,9,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139781
  decide +kernel

theorem step98761 : Forces 14 118 13 [1,3,0,0,10,0,7,0,9,12,5,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57703 : Forces 14 118 12 [1,3,0,0,10,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step98756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98757⟩, step98758⟩, True.intro⟩, step98759⟩, True.intro⟩, step98760⟩, True.intro⟩, step98761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31444 : Forces 14 118 11 [1,3,0,0,10,0,7,0,9,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57703
  decide +kernel

theorem step31445 : Forces 14 118 11 [1,3,0,0,0,10,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842059218c6)] ?_
  decide +kernel

theorem step31446 : Forces 14 118 11 [1,3,0,0,0,0,7,10,9,0,5,6,2] [] Required := by
  refine priced 10005 [(556,p 0x366a92314816a39344f2c518828c2),(1111,p 0x16a50f2cb1c318818c2),(555,p 0x14a50f2c91c318818c2),(1667,p 0x6962108)] ?_
  decide +kernel

theorem step31447 : Forces 14 118 11 [1,3,0,0,0,0,7,0,9,10,5,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step17238 : Forces 14 118 10 [1,3,0,0,0,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step31441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31442⟩, step31443⟩, step31444⟩, step31445⟩, True.intro⟩, step31446⟩, True.intro⟩, step31447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17239 : Forces 14 118 10 [1,3,0,0,0,0,7,0,0,9,5,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x2e990838f34b24318818c2),(1428,p 0x26990838f3491c318818c2),(1429,p 0x132108162108)] ?_
  decide +kernel

theorem step8358 : Forces 14 118 9 [1,3,0,0,0,0,7,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step17232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17233⟩, step17234⟩, step17235⟩, step17236⟩, True.intro⟩, step17237⟩, step17238⟩, step17239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3467 : Forces 14 118 8 [1,3,0,0,0,0,7,0,0,0,5,6,2] [] Required := by
  refine advance 11 13 ?_ step8358
  decide +kernel

theorem step17240 : Forces 14 118 10 [1,3,0,0,0,0,0,7,0,0,5,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step17241 : Forces 14 118 10 [1,3,9,0,0,0,0,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 10 13 13 ?_
  decide +kernel

theorem step31448 : Forces 14 118 11 [1,3,0,9,0,0,0,7,0,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step31449 : Forces 14 118 11 [1,3,10,9,0,0,0,7,0,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31450 : Forces 14 118 11 [1,3,0,9,10,0,0,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x174c94a089a318a1c318818c2),(3334,p 0x1525291e318c)] ?_
  decide +kernel

theorem step98762 : Forces 14 118 13 [1,3,0,9,0,10,0,7,0,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step98763 : Forces 14 118 13 [1,3,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step98764 : Forces 14 118 13 [1,3,0,9,12,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d525282241cc24418820c2),(1666,p 0x5494a439ce),(1667,p 0x94a439ce),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step98765 : Forces 14 118 13 [1,3,0,9,0,10,12,7,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271a314824418820c2),(1666,p 0x5494a4294a),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step98766 : Forces 14 118 13 [1,3,0,9,0,10,0,7,12,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd96a49320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step98767 : Forces 14 118 13 [1,3,0,9,0,10,0,7,0,12,5,6,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57704 : Forces 14 118 12 [1,3,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step98762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98763⟩, True.intro⟩, step98764⟩, True.intro⟩, step98765⟩, True.intro⟩, step98766⟩, step98767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31451 : Forces 14 118 11 [1,3,0,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57704
  decide +kernel

theorem step31452 : Forces 14 118 11 [1,3,0,9,0,0,10,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step31453 : Forces 14 118 11 [1,3,0,9,0,0,0,7,10,0,5,6,2] [] Required := by
  refine priced 9999 [(392,p 0x366a922d482689e31482c518828c2),(784,p 0x365a9229482689a314824418820c2),(589,p 0xa52879a294a1c318818c2),(3137,p 0x79a294a)] ?_
  decide +kernel

theorem step31454 : Forces 14 118 11 [1,3,0,9,0,0,0,7,0,10,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x1525282279a294824318818c2),(1,p 0x94a479a294a)] ?_
  decide +kernel

theorem step17242 : Forces 14 118 10 [1,3,0,9,0,0,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step31448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31449⟩, True.intro⟩, step31450⟩, step31451⟩, step31452⟩, True.intro⟩, step31453⟩, step31454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17243 : Forces 14 118 10 [1,3,0,0,9,0,0,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x5d325282268c628b1c318818c2),(3334,p 0x2a4a523c63182108)] ?_
  decide +kernel

theorem step31455 : Forces 14 118 11 [1,3,0,0,0,9,0,7,0,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step31456 : Forces 14 118 11 [1,3,10,0,0,9,0,7,0,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step98768 : Forces 14 118 13 [1,3,0,10,0,9,0,7,0,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step98769 : Forces 14 118 13 [1,3,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step165123 : Forces 14 118 15 [1,3,0,10,12,9,0,7,0,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step165124 : Forces 14 118 15 [1,3,14,10,12,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step165125 : Forces 14 118 15 [1,3,0,10,12,9,14,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step165126 : Forces 14 118 15 [1,3,0,10,12,9,0,7,14,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step165127 : Forces 14 118 15 [1,3,0,10,12,9,0,7,0,14,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x1725282241cc24418820c2)] ?_
  decide +kernel

theorem step139782 : Forces 14 118 14 [1,3,0,10,12,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step165123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165125⟩, True.intro⟩, step165126⟩, step165127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98770 : Forces 14 118 13 [1,3,0,10,12,9,0,7,0,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139782
  decide +kernel

theorem step98771 : Forces 14 118 13 [1,3,0,10,0,9,12,7,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271a314824418820c2),(1666,p 0x5494a4294a),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step165128 : Forces 14 118 15 [1,3,0,10,0,9,0,7,12,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step165129 : Forces 14 118 15 [1,3,14,10,0,9,0,7,12,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step175778 : Forces 14 118 16 [1,3,0,10,14,9,0,7,12,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175779 : Forces 14 118 16 [1,3,15,10,14,9,0,7,12,0,5,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175780 : Forces 14 118 16 [1,3,0,10,14,9,15,7,12,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step175781 : Forces 14 118 16 [1,3,0,10,14,9,0,7,12,15,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step165130 : Forces 14 118 15 [1,3,0,10,14,9,0,7,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step175778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175780⟩, True.intro⟩, True.intro⟩, step175781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165131 : Forces 14 118 15 [1,3,0,10,0,9,14,7,12,0,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d491a314824418820c2)] ?_
  decide +kernel

theorem step165132 : Forces 14 118 15 [1,3,0,10,0,9,0,7,12,14,5,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139783 : Forces 14 118 14 [1,3,0,10,0,9,0,7,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step165128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165129⟩, True.intro⟩, step165130⟩, True.intro⟩, step165131⟩, True.intro⟩, True.intro⟩, step165132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98772 : Forces 14 118 13 [1,3,0,10,0,9,0,7,12,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139783
  decide +kernel

theorem step98773 : Forces 14 118 13 [1,3,0,10,0,9,0,7,0,12,5,6,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57705 : Forces 14 118 12 [1,3,0,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step98768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98769⟩, True.intro⟩, step98770⟩, True.intro⟩, step98771⟩, True.intro⟩, step98772⟩, step98773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31457 : Forces 14 118 11 [1,3,0,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57705
  decide +kernel

theorem step31458 : Forces 14 118 11 [1,3,0,0,10,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x174c94a088e730b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step31459 : Forces 14 118 11 [1,3,0,0,0,9,10,7,0,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b5ca4a04a4e3cd24418820c2),(1,p 0xba64a5034b1c318818c2),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step31460 : Forces 14 118 11 [1,3,0,0,0,9,0,7,10,0,5,6,2] [] Required := by
  refine priced 10002 [(741,p 0x366a922d482649cc3cd24418820c2),(740,p 0x2d4a2239cc3491c318818c2),(1112,p 0xa52839ce2c91c318818c2),(1481,p 0x1ce7162108),(2222,p 0x162108)] ?_
  decide +kernel

theorem step31461 : Forces 14 118 11 [1,3,0,0,0,9,0,7,0,10,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step17244 : Forces 14 118 10 [1,3,0,0,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step31455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31456⟩, step31457⟩, step31458⟩, True.intro⟩, step31459⟩, True.intro⟩, step31460⟩, step31461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17245 : Forces 14 118 10 [1,3,0,0,0,0,9,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step17246 : Forces 14 118 10 [1,3,0,0,0,0,0,7,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xa52879a59218c6)] ?_
  decide +kernel

theorem step17247 : Forces 14 118 10 [1,3,0,0,0,0,0,7,0,9,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e52504d13cd24418820c2)] ?_
  decide +kernel

theorem step8359 : Forces 14 118 9 [1,3,0,0,0,0,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step17240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17241⟩, step17242⟩, step17243⟩, step17244⟩, step17245⟩, True.intro⟩, step17246⟩, step17247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3468 : Forces 14 118 8 [1,3,0,0,0,0,0,7,0,0,5,6,2] [] Required := by
  refine advance 11 13 ?_ step8359
  decide +kernel

end Pure14L118
