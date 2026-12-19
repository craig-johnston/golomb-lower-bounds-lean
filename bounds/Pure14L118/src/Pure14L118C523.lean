import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33030 : Forces 14 118 11 [1,3,0,9,0,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step33031 : Forces 14 118 11 [1,3,10,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step62976 : Forces 14 118 12 [1,3,0,9,10,0,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step62977 : Forces 14 118 12 [1,3,11,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109328 : Forces 14 118 13 [1,3,0,9,10,11,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step109329 : Forces 14 118 13 [1,3,12,9,10,11,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167091 : Forces 14 118 15 [1,3,0,9,10,11,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167092 : Forces 14 118 15 [1,3,14,9,10,11,12,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step182879 : Forces 14 118 17 [1,3,0,9,10,11,12,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182880 : Forces 14 118 17 [1,3,16,9,10,11,12,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182881 : Forces 14 118 17 [1,3,0,9,10,11,12,14,6,16,8,5,2] [] Required := by
  refine collision 5 8 8 13 37 ?_
  decide +kernel

theorem step177125 : Forces 14 118 16 [1,3,0,9,10,11,12,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167093 : Forces 14 118 15 [1,3,0,9,10,11,12,14,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177125
  decide +kernel

theorem step167094 : Forces 14 118 15 [1,3,0,9,10,11,12,0,6,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 33 ?_
  decide +kernel

theorem step148439 : Forces 14 118 14 [1,3,0,9,10,11,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167093⟩, True.intro⟩, step167094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109330 : Forces 14 118 13 [1,3,0,9,10,11,12,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148439
  decide +kernel

theorem step167095 : Forces 14 118 15 [1,3,0,9,10,11,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167096 : Forces 14 118 15 [1,3,14,9,10,11,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182882 : Forces 14 118 17 [1,3,0,9,10,11,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182883 : Forces 14 118 17 [1,3,16,9,10,11,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step182884 : Forces 14 118 17 [1,3,0,9,10,11,14,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 8 13 37 ?_
  decide +kernel

theorem step177126 : Forces 14 118 16 [1,3,0,9,10,11,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167097 : Forces 14 118 15 [1,3,0,9,10,11,14,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177126
  decide +kernel

theorem step167098 : Forces 14 118 15 [1,3,0,9,10,11,0,12,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step148440 : Forces 14 118 14 [1,3,0,9,10,11,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167097⟩, True.intro⟩, True.intro⟩, step167098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109331 : Forces 14 118 13 [1,3,0,9,10,11,0,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148440
  decide +kernel

theorem step109332 : Forces 14 118 13 [1,3,0,9,10,11,0,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step62978 : Forces 14 118 12 [1,3,0,9,10,11,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109330⟩, step109331⟩, True.intro⟩, step109332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109333 : Forces 14 118 13 [1,3,0,9,10,0,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109334 : Forces 14 118 13 [1,3,12,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167099 : Forces 14 118 15 [1,3,0,9,10,12,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167100 : Forces 14 118 15 [1,3,14,9,10,12,11,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step167101 : Forces 14 118 15 [1,3,0,9,10,12,11,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step167102 : Forces 14 118 15 [1,3,0,9,10,12,11,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step148441 : Forces 14 118 14 [1,3,0,9,10,12,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167101⟩, True.intro⟩, step167102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109335 : Forces 14 118 13 [1,3,0,9,10,12,11,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148441
  decide +kernel

theorem step167103 : Forces 14 118 15 [1,3,0,9,10,0,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167104 : Forces 14 118 15 [1,3,14,9,10,0,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182885 : Forces 14 118 17 [1,3,0,9,10,14,11,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182886 : Forces 14 118 17 [1,3,16,9,10,14,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182887 : Forces 14 118 17 [1,3,0,9,10,14,11,12,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step177127 : Forces 14 118 16 [1,3,0,9,10,14,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167105 : Forces 14 118 15 [1,3,0,9,10,14,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177127
  decide +kernel

theorem step167106 : Forces 14 118 15 [1,3,0,9,10,0,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148442 : Forces 14 118 14 [1,3,0,9,10,0,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167104⟩, True.intro⟩, True.intro⟩, step167105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109336 : Forces 14 118 13 [1,3,0,9,10,0,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148442
  decide +kernel

theorem step109337 : Forces 14 118 13 [1,3,0,9,10,0,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62979 : Forces 14 118 12 [1,3,0,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109334⟩, True.intro⟩, True.intro⟩, step109335⟩, True.intro⟩, step109336⟩, True.intro⟩, step109337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109338 : Forces 14 118 13 [1,3,0,9,10,0,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step109339 : Forces 14 118 13 [1,3,12,9,10,0,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167107 : Forces 14 118 15 [1,3,0,9,10,12,0,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167108 : Forces 14 118 15 [1,3,14,9,10,12,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167109 : Forces 14 118 15 [1,3,0,9,10,12,14,11,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step167110 : Forces 14 118 15 [1,3,0,9,10,12,0,11,6,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step148443 : Forces 14 118 14 [1,3,0,9,10,12,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167109⟩, True.intro⟩, True.intro⟩, step167110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109340 : Forces 14 118 13 [1,3,0,9,10,12,0,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148443
  decide +kernel

theorem step167111 : Forces 14 118 15 [1,3,0,9,10,0,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167112 : Forces 14 118 15 [1,3,14,9,10,0,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182888 : Forces 14 118 17 [1,3,0,9,10,14,12,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182889 : Forces 14 118 17 [1,3,16,9,10,14,12,11,6,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182890 : Forces 14 118 17 [1,3,0,9,10,14,12,11,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step177128 : Forces 14 118 16 [1,3,0,9,10,14,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167113 : Forces 14 118 15 [1,3,0,9,10,14,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177128
  decide +kernel

theorem step167114 : Forces 14 118 15 [1,3,0,9,10,0,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148444 : Forces 14 118 14 [1,3,0,9,10,0,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167112⟩, True.intro⟩, True.intro⟩, step167113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109341 : Forces 14 118 13 [1,3,0,9,10,0,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148444
  decide +kernel

theorem step109342 : Forces 14 118 13 [1,3,0,9,10,0,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step62980 : Forces 14 118 12 [1,3,0,9,10,0,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109339⟩, True.intro⟩, True.intro⟩, step109340⟩, step109341⟩, True.intro⟩, True.intro⟩, step109342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62981 : Forces 14 118 12 [1,3,0,9,10,0,0,0,6,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step33032 : Forces 14 118 11 [1,3,0,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step62976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62977⟩, True.intro⟩, True.intro⟩, step62978⟩, step62979⟩, step62980⟩, True.intro⟩, step62981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62982 : Forces 14 118 12 [1,3,0,9,0,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step62983 : Forces 14 118 12 [1,3,11,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109343 : Forces 14 118 13 [1,3,0,9,11,10,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step109344 : Forces 14 118 13 [1,3,12,9,11,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167115 : Forces 14 118 15 [1,3,0,9,11,10,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167116 : Forces 14 118 15 [1,3,14,9,11,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step167117 : Forces 14 118 15 [1,3,0,9,11,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step167118 : Forces 14 118 15 [1,3,0,9,11,10,12,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step148445 : Forces 14 118 14 [1,3,0,9,11,10,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167117⟩, True.intro⟩, step167118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109345 : Forces 14 118 13 [1,3,0,9,11,10,12,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148445
  decide +kernel

theorem step167119 : Forces 14 118 15 [1,3,0,9,11,10,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167120 : Forces 14 118 15 [1,3,14,9,11,10,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182891 : Forces 14 118 17 [1,3,0,9,11,10,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182892 : Forces 14 118 17 [1,3,16,9,11,10,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step182893 : Forces 14 118 17 [1,3,0,9,11,10,14,12,6,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step177129 : Forces 14 118 16 [1,3,0,9,11,10,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167121 : Forces 14 118 15 [1,3,0,9,11,10,14,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177129
  decide +kernel

theorem step167122 : Forces 14 118 15 [1,3,0,9,11,10,0,12,6,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step148446 : Forces 14 118 14 [1,3,0,9,11,10,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167121⟩, True.intro⟩, True.intro⟩, step167122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109346 : Forces 14 118 13 [1,3,0,9,11,10,0,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148446
  decide +kernel

theorem step109347 : Forces 14 118 13 [1,3,0,9,11,10,0,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62984 : Forces 14 118 12 [1,3,0,9,11,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109345⟩, step109346⟩, True.intro⟩, step109347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109348 : Forces 14 118 13 [1,3,0,9,0,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109349 : Forces 14 118 13 [1,3,12,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109350 : Forces 14 118 13 [1,3,0,9,12,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step167123 : Forces 14 118 15 [1,3,0,9,0,10,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167124 : Forces 14 118 15 [1,3,14,9,0,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step167125 : Forces 14 118 15 [1,3,0,9,14,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step167126 : Forces 14 118 15 [1,3,0,9,0,10,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148447 : Forces 14 118 14 [1,3,0,9,0,10,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167124⟩, True.intro⟩, step167125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109351 : Forces 14 118 13 [1,3,0,9,0,10,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148447
  decide +kernel

theorem step109352 : Forces 14 118 13 [1,3,0,9,0,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62985 : Forces 14 118 12 [1,3,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109349⟩, True.intro⟩, step109350⟩, True.intro⟩, True.intro⟩, step109351⟩, True.intro⟩, step109352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109353 : Forces 14 118 13 [1,3,0,9,0,10,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step109354 : Forces 14 118 13 [1,3,12,9,0,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167127 : Forces 14 118 15 [1,3,0,9,12,10,0,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167128 : Forces 14 118 15 [1,3,14,9,12,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167129 : Forces 14 118 15 [1,3,0,9,12,10,14,11,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step167130 : Forces 14 118 15 [1,3,0,9,12,10,0,11,6,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step148448 : Forces 14 118 14 [1,3,0,9,12,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167129⟩, True.intro⟩, True.intro⟩, step167130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109355 : Forces 14 118 13 [1,3,0,9,12,10,0,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148448
  decide +kernel

theorem step167131 : Forces 14 118 15 [1,3,0,9,0,10,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167132 : Forces 14 118 15 [1,3,14,9,0,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167133 : Forces 14 118 15 [1,3,0,9,14,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step167134 : Forces 14 118 15 [1,3,0,9,0,10,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148449 : Forces 14 118 14 [1,3,0,9,0,10,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167132⟩, True.intro⟩, step167133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109356 : Forces 14 118 13 [1,3,0,9,0,10,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148449
  decide +kernel

theorem step109357 : Forces 14 118 13 [1,3,0,9,0,10,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62986 : Forces 14 118 12 [1,3,0,9,0,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109354⟩, True.intro⟩, step109355⟩, True.intro⟩, step109356⟩, True.intro⟩, True.intro⟩, step109357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62987 : Forces 14 118 12 [1,3,0,9,0,10,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step33033 : Forces 14 118 11 [1,3,0,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step62982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62983⟩, True.intro⟩, step62984⟩, True.intro⟩, step62985⟩, step62986⟩, True.intro⟩, step62987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62988 : Forces 14 118 12 [1,3,0,9,0,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step62989 : Forces 14 118 12 [1,3,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109358 : Forces 14 118 13 [1,3,0,9,11,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109359 : Forces 14 118 13 [1,3,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167135 : Forces 14 118 15 [1,3,0,9,11,12,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167136 : Forces 14 118 15 [1,3,14,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step167137 : Forces 14 118 15 [1,3,0,9,11,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step167138 : Forces 14 118 15 [1,3,0,9,11,12,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step148450 : Forces 14 118 14 [1,3,0,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167137⟩, True.intro⟩, step167138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109360 : Forces 14 118 13 [1,3,0,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148450
  decide +kernel

theorem step167139 : Forces 14 118 15 [1,3,0,9,11,0,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167140 : Forces 14 118 15 [1,3,14,9,11,0,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182894 : Forces 14 118 17 [1,3,0,9,11,14,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182895 : Forces 14 118 17 [1,3,16,9,11,14,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step182896 : Forces 14 118 17 [1,3,0,9,11,14,10,12,6,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step177130 : Forces 14 118 16 [1,3,0,9,11,14,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167141 : Forces 14 118 15 [1,3,0,9,11,14,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177130
  decide +kernel

theorem step167142 : Forces 14 118 15 [1,3,0,9,11,0,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148451 : Forces 14 118 14 [1,3,0,9,11,0,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167140⟩, True.intro⟩, True.intro⟩, step167141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109361 : Forces 14 118 13 [1,3,0,9,11,0,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148451
  decide +kernel

theorem step109362 : Forces 14 118 13 [1,3,0,9,11,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62990 : Forces 14 118 12 [1,3,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109359⟩, True.intro⟩, True.intro⟩, step109360⟩, True.intro⟩, step109361⟩, True.intro⟩, step109362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109363 : Forces 14 118 13 [1,3,0,9,0,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109364 : Forces 14 118 13 [1,3,12,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109365 : Forces 14 118 13 [1,3,0,9,12,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step167143 : Forces 14 118 15 [1,3,0,9,0,11,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167144 : Forces 14 118 15 [1,3,14,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182897 : Forces 14 118 17 [1,3,0,9,14,11,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182898 : Forces 14 118 17 [1,3,16,9,14,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step182899 : Forces 14 118 17 [1,3,0,9,14,11,10,12,6,16,8,5,2] [] Required := by
  refine collision 4 7 8 12 35 ?_
  decide +kernel

theorem step177131 : Forces 14 118 16 [1,3,0,9,14,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167145 : Forces 14 118 15 [1,3,0,9,14,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177131
  decide +kernel

theorem step167146 : Forces 14 118 15 [1,3,0,9,0,11,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148452 : Forces 14 118 14 [1,3,0,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167144⟩, True.intro⟩, step167145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109366 : Forces 14 118 13 [1,3,0,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148452
  decide +kernel

theorem step109367 : Forces 14 118 13 [1,3,0,9,0,11,10,0,6,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62991 : Forces 14 118 12 [1,3,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109364⟩, True.intro⟩, step109365⟩, True.intro⟩, True.intro⟩, step109366⟩, True.intro⟩, step109367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109368 : Forces 14 118 13 [1,3,0,9,0,0,10,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step109369 : Forces 14 118 13 [1,3,12,9,0,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109370 : Forces 14 118 13 [1,3,0,9,12,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step167147 : Forces 14 118 15 [1,3,0,9,0,12,10,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167148 : Forces 14 118 15 [1,3,14,9,0,12,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182900 : Forces 14 118 17 [1,3,0,9,14,12,10,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182901 : Forces 14 118 17 [1,3,16,9,14,12,10,11,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182902 : Forces 14 118 17 [1,3,0,9,14,12,10,11,6,16,8,5,2] [] Required := by
  refine collision 3 6 8 12 35 ?_
  decide +kernel

theorem step177132 : Forces 14 118 16 [1,3,0,9,14,12,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167149 : Forces 14 118 15 [1,3,0,9,14,12,10,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177132
  decide +kernel

theorem step167150 : Forces 14 118 15 [1,3,0,9,0,12,10,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step148453 : Forces 14 118 14 [1,3,0,9,0,12,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167148⟩, True.intro⟩, step167149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109371 : Forces 14 118 13 [1,3,0,9,0,12,10,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148453
  decide +kernel

theorem step109372 : Forces 14 118 13 [1,3,0,9,0,0,10,11,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step62992 : Forces 14 118 12 [1,3,0,9,0,0,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109369⟩, True.intro⟩, step109370⟩, step109371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62993 : Forces 14 118 12 [1,3,0,9,0,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33034 : Forces 14 118 11 [1,3,0,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step62988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62989⟩, True.intro⟩, step62990⟩, step62991⟩, True.intro⟩, step62992⟩, True.intro⟩, step62993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62994 : Forces 14 118 12 [1,3,0,9,0,0,0,10,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step62995 : Forces 14 118 12 [1,3,11,9,0,0,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109373 : Forces 14 118 13 [1,3,0,9,11,0,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step109374 : Forces 14 118 13 [1,3,12,9,11,0,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167151 : Forces 14 118 15 [1,3,0,9,11,12,0,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167152 : Forces 14 118 15 [1,3,14,9,11,12,0,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step185625 : Forces 14 118 18 [1,3,0,9,11,12,14,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185626 : Forces 14 118 18 [1,3,17,9,11,12,14,10,6,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step185627 : Forces 14 118 18 [1,3,0,9,11,12,14,10,6,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step182903 : Forces 14 118 17 [1,3,0,9,11,12,14,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177133 : Forces 14 118 16 [1,3,0,9,11,12,14,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182903
  decide +kernel

theorem step167153 : Forces 14 118 15 [1,3,0,9,11,12,14,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177133
  decide +kernel

theorem step167154 : Forces 14 118 15 [1,3,0,9,11,12,0,10,6,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step148454 : Forces 14 118 14 [1,3,0,9,11,12,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167153⟩, True.intro⟩, True.intro⟩, step167154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109375 : Forces 14 118 13 [1,3,0,9,11,12,0,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148454
  decide +kernel

theorem step167155 : Forces 14 118 15 [1,3,0,9,11,0,12,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167156 : Forces 14 118 15 [1,3,14,9,11,0,12,10,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step185628 : Forces 14 118 18 [1,3,0,9,11,14,12,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185629 : Forces 14 118 18 [1,3,17,9,11,14,12,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step185630 : Forces 14 118 18 [1,3,0,9,11,14,12,10,6,17,8,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step182904 : Forces 14 118 17 [1,3,0,9,11,14,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177134 : Forces 14 118 16 [1,3,0,9,11,14,12,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182904
  decide +kernel

theorem step167157 : Forces 14 118 15 [1,3,0,9,11,14,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177134
  decide +kernel

theorem step167158 : Forces 14 118 15 [1,3,0,9,11,0,12,10,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148455 : Forces 14 118 14 [1,3,0,9,11,0,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167156⟩, True.intro⟩, True.intro⟩, step167157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109376 : Forces 14 118 13 [1,3,0,9,11,0,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148455
  decide +kernel

theorem step109377 : Forces 14 118 13 [1,3,0,9,11,0,0,10,6,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62996 : Forces 14 118 12 [1,3,0,9,11,0,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109374⟩, True.intro⟩, True.intro⟩, step109375⟩, step109376⟩, True.intro⟩, True.intro⟩, step109377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109378 : Forces 14 118 13 [1,3,0,9,0,11,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step109379 : Forces 14 118 13 [1,3,12,9,0,11,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167159 : Forces 14 118 15 [1,3,0,9,12,11,0,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167160 : Forces 14 118 15 [1,3,14,9,12,11,0,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step185631 : Forces 14 118 18 [1,3,0,9,12,11,14,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185632 : Forces 14 118 18 [1,3,17,9,12,11,14,10,6,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step185633 : Forces 14 118 18 [1,3,0,9,12,11,14,10,6,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step182905 : Forces 14 118 17 [1,3,0,9,12,11,14,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177135 : Forces 14 118 16 [1,3,0,9,12,11,14,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182905
  decide +kernel

theorem step167161 : Forces 14 118 15 [1,3,0,9,12,11,14,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177135
  decide +kernel

theorem step167162 : Forces 14 118 15 [1,3,0,9,12,11,0,10,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step148456 : Forces 14 118 14 [1,3,0,9,12,11,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167161⟩, True.intro⟩, True.intro⟩, step167162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109380 : Forces 14 118 13 [1,3,0,9,12,11,0,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148456
  decide +kernel

theorem step167163 : Forces 14 118 15 [1,3,0,9,0,11,12,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167164 : Forces 14 118 15 [1,3,14,9,0,11,12,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step167165 : Forces 14 118 15 [1,3,0,9,14,11,12,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step167166 : Forces 14 118 15 [1,3,0,9,0,11,12,10,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148457 : Forces 14 118 14 [1,3,0,9,0,11,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167164⟩, True.intro⟩, step167165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109381 : Forces 14 118 13 [1,3,0,9,0,11,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148457
  decide +kernel

theorem step109382 : Forces 14 118 13 [1,3,0,9,0,11,0,10,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62997 : Forces 14 118 12 [1,3,0,9,0,11,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109379⟩, True.intro⟩, step109380⟩, True.intro⟩, step109381⟩, True.intro⟩, True.intro⟩, step109382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109383 : Forces 14 118 13 [1,3,0,9,0,0,11,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step109384 : Forces 14 118 13 [1,3,12,9,0,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109385 : Forces 14 118 13 [1,3,0,9,12,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step167167 : Forces 14 118 15 [1,3,0,9,0,12,11,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167168 : Forces 14 118 15 [1,3,14,9,0,12,11,10,6,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step167169 : Forces 14 118 15 [1,3,0,9,14,12,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step167170 : Forces 14 118 15 [1,3,0,9,0,12,11,10,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step148458 : Forces 14 118 14 [1,3,0,9,0,12,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167168⟩, True.intro⟩, step167169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109386 : Forces 14 118 13 [1,3,0,9,0,12,11,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148458
  decide +kernel

theorem step109387 : Forces 14 118 13 [1,3,0,9,0,0,11,10,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step62998 : Forces 14 118 12 [1,3,0,9,0,0,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109384⟩, True.intro⟩, step109385⟩, step109386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62999 : Forces 14 118 12 [1,3,0,9,0,0,0,10,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step33035 : Forces 14 118 11 [1,3,0,9,0,0,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step62994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62995⟩, True.intro⟩, step62996⟩, step62997⟩, step62998⟩, True.intro⟩, True.intro⟩, step62999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33036 : Forces 14 118 11 [1,3,0,9,0,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step17586 : Forces 14 118 10 [1,3,0,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step33030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33031⟩, True.intro⟩, step33032⟩, step33033⟩, step33034⟩, step33035⟩, True.intro⟩, step33036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
