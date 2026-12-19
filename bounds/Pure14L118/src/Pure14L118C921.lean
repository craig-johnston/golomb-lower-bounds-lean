import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40322 : Forces 14 118 11 [1,6,0,0,8,0,0,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step40323 : Forces 14 118 11 [1,6,10,0,8,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 10003 [(667,p 0x366a9255344731468a41852082902),(2000,p 0x52944cf3463142108),(2000,p 0x14a5113c63182108)] ?_
  decide +kernel

theorem step77339 : Forces 14 118 12 [1,6,0,10,8,0,0,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step77340 : Forces 14 118 12 [1,6,11,10,8,0,0,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step77341 : Forces 14 118 12 [1,6,0,10,8,11,0,0,4,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730739439c834518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step156955 : Forces 14 118 14 [1,6,0,10,8,0,11,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156956 : Forces 14 118 14 [1,6,13,10,8,0,11,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4473143188),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step156957 : Forces 14 118 14 [1,6,0,10,8,13,11,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step179969 : Forces 14 118 16 [1,6,0,10,8,0,11,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179970 : Forces 14 118 16 [1,6,15,10,8,0,11,13,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904473143188)] ?_
  decide +kernel

theorem step184418 : Forces 14 118 17 [1,6,0,10,8,15,11,13,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184419 : Forces 14 118 17 [1,6,16,10,8,15,11,13,4,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step184420 : Forces 14 118 17 [1,6,0,10,8,15,11,13,4,16,9,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step179971 : Forces 14 118 16 [1,6,0,10,8,15,11,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179972 : Forces 14 118 16 [1,6,0,10,8,0,11,13,4,15,9,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step171974 : Forces 14 118 15 [1,6,0,10,8,0,11,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step179969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179970⟩, True.intro⟩, True.intro⟩, step179971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156958 : Forces 14 118 14 [1,6,0,10,8,0,11,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171974
  decide +kernel

theorem step156959 : Forces 14 118 14 [1,6,0,10,8,0,11,0,4,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125334 : Forces 14 118 13 [1,6,0,10,8,0,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step156955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156956⟩, True.intro⟩, True.intro⟩, step156957⟩, True.intro⟩, step156958⟩, True.intro⟩, step156959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77342 : Forces 14 118 12 [1,6,0,10,8,0,11,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125334
  decide +kernel

theorem step77343 : Forces 14 118 12 [1,6,0,10,8,0,0,11,4,0,9,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step77344 : Forces 14 118 12 [1,6,0,10,8,0,0,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step40324 : Forces 14 118 11 [1,6,0,10,8,0,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77340⟩, True.intro⟩, True.intro⟩, step77341⟩, step77342⟩, step77343⟩, True.intro⟩, step77344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77345 : Forces 14 118 12 [1,6,0,0,8,10,0,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step77346 : Forces 14 118 12 [1,6,11,0,8,10,0,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step156960 : Forces 14 118 14 [1,6,0,11,8,10,0,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step156961 : Forces 14 118 14 [1,6,13,11,8,10,0,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step179973 : Forces 14 118 16 [1,6,0,11,8,10,13,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179974 : Forces 14 118 16 [1,6,15,11,8,10,13,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c)] ?_
  decide +kernel

theorem step179975 : Forces 14 118 16 [1,6,0,11,8,10,13,15,4,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179976 : Forces 14 118 16 [1,6,0,11,8,10,13,0,4,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step171975 : Forces 14 118 15 [1,6,0,11,8,10,13,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step179973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179975⟩, True.intro⟩, step179976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156962 : Forces 14 118 14 [1,6,0,11,8,10,13,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171975
  decide +kernel

theorem step156963 : Forces 14 118 14 [1,6,0,11,8,10,0,13,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step156964 : Forces 14 118 14 [1,6,0,11,8,10,0,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step125335 : Forces 14 118 13 [1,6,0,11,8,10,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step156960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156962⟩, step156963⟩, True.intro⟩, step156964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77347 : Forces 14 118 12 [1,6,0,11,8,10,0,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125335
  decide +kernel

theorem step156965 : Forces 14 118 14 [1,6,0,0,8,10,11,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step156966 : Forces 14 118 14 [1,6,13,0,8,10,11,0,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4894202908)] ?_
  decide +kernel

theorem step156967 : Forces 14 118 14 [1,6,0,13,8,10,11,0,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step179977 : Forces 14 118 16 [1,6,0,0,8,10,11,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step179978 : Forces 14 118 16 [1,6,15,0,8,10,11,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step184421 : Forces 14 118 17 [1,6,0,15,8,10,11,13,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184422 : Forces 14 118 17 [1,6,16,15,8,10,11,13,4,0,9,3,2] [] Required := by
  refine collision 0 4 5 9 38 ?_
  decide +kernel

theorem step184423 : Forces 14 118 17 [1,6,0,15,8,10,11,13,4,16,9,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step179979 : Forces 14 118 16 [1,6,0,15,8,10,11,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179980 : Forces 14 118 16 [1,6,0,0,8,10,11,13,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step171976 : Forces 14 118 15 [1,6,0,0,8,10,11,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step179977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179978⟩, step179979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156968 : Forces 14 118 14 [1,6,0,0,8,10,11,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171976
  decide +kernel

theorem step156969 : Forces 14 118 14 [1,6,0,0,8,10,11,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step125336 : Forces 14 118 13 [1,6,0,0,8,10,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step156965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156966⟩, step156967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156968⟩, True.intro⟩, step156969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77348 : Forces 14 118 12 [1,6,0,0,8,10,11,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125336
  decide +kernel

theorem step77349 : Forces 14 118 12 [1,6,0,0,8,10,0,11,4,0,9,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step77350 : Forces 14 118 12 [1,6,0,0,8,10,0,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step40325 : Forces 14 118 11 [1,6,0,0,8,10,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77346⟩, step77347⟩, True.intro⟩, True.intro⟩, step77348⟩, step77349⟩, True.intro⟩, step77350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77351 : Forces 14 118 12 [1,6,0,0,8,0,10,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step156970 : Forces 14 118 14 [1,6,11,0,8,0,10,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step156971 : Forces 14 118 14 [1,6,11,13,8,0,10,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4473143188),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step179981 : Forces 14 118 16 [1,6,11,0,8,13,10,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step179982 : Forces 14 118 16 [1,6,11,15,8,13,10,0,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step179983 : Forces 14 118 16 [1,6,11,0,8,13,10,15,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step179984 : Forces 14 118 16 [1,6,11,0,8,13,10,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step171977 : Forces 14 118 15 [1,6,11,0,8,13,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step179981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179983⟩, True.intro⟩, step179984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156972 : Forces 14 118 14 [1,6,11,0,8,13,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171977
  decide +kernel

theorem step156973 : Forces 14 118 14 [1,6,11,0,8,0,10,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step156974 : Forces 14 118 14 [1,6,11,0,8,0,10,0,4,13,9,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step125337 : Forces 14 118 13 [1,6,11,0,8,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step156970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156971⟩, True.intro⟩, step156972⟩, True.intro⟩, step156973⟩, True.intro⟩, step156974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77352 : Forces 14 118 12 [1,6,11,0,8,0,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125337
  decide +kernel

theorem step156975 : Forces 14 118 14 [1,6,0,11,8,0,10,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156976 : Forces 14 118 14 [1,6,13,11,8,0,10,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step179985 : Forces 14 118 16 [1,6,0,11,8,13,10,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179986 : Forces 14 118 16 [1,6,15,11,8,13,10,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step179987 : Forces 14 118 16 [1,6,0,11,8,13,10,15,4,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179988 : Forces 14 118 16 [1,6,0,11,8,13,10,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step171978 : Forces 14 118 15 [1,6,0,11,8,13,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step179985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179987⟩, True.intro⟩, step179988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156977 : Forces 14 118 14 [1,6,0,11,8,13,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171978
  decide +kernel

theorem step179989 : Forces 14 118 16 [1,6,0,11,8,0,10,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step184424 : Forces 14 118 17 [1,6,15,11,8,0,10,13,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184425 : Forces 14 118 17 [1,6,15,11,8,16,10,13,4,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step184426 : Forces 14 118 17 [1,6,15,11,8,0,10,13,4,16,9,3,2] [] Required := by
  refine collision 2 5 8 13 34 ?_
  decide +kernel

theorem step179990 : Forces 14 118 16 [1,6,15,11,8,0,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179991 : Forces 14 118 16 [1,6,0,11,8,15,10,13,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step179992 : Forces 14 118 16 [1,6,0,11,8,0,10,13,4,15,9,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step171979 : Forces 14 118 15 [1,6,0,11,8,0,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step179989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179990⟩, True.intro⟩, True.intro⟩, step179991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156978 : Forces 14 118 14 [1,6,0,11,8,0,10,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171979
  decide +kernel

theorem step156979 : Forces 14 118 14 [1,6,0,11,8,0,10,0,4,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125338 : Forces 14 118 13 [1,6,0,11,8,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step156975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156976⟩, True.intro⟩, True.intro⟩, step156977⟩, True.intro⟩, step156978⟩, True.intro⟩, step156979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77353 : Forces 14 118 12 [1,6,0,11,8,0,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125338
  decide +kernel

theorem step156980 : Forces 14 118 14 [1,6,0,0,8,11,10,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step156981 : Forces 14 118 14 [1,6,13,0,8,11,10,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step156982 : Forces 14 118 14 [1,6,0,13,8,11,10,0,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step179993 : Forces 14 118 16 [1,6,0,0,8,11,10,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step179994 : Forces 14 118 16 [1,6,15,0,8,11,10,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step179995 : Forces 14 118 16 [1,6,0,15,8,11,10,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step179996 : Forces 14 118 16 [1,6,0,0,8,11,10,13,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step171980 : Forces 14 118 15 [1,6,0,0,8,11,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step179993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179994⟩, step179995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156983 : Forces 14 118 14 [1,6,0,0,8,11,10,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171980
  decide +kernel

theorem step156984 : Forces 14 118 14 [1,6,0,0,8,11,10,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step125339 : Forces 14 118 13 [1,6,0,0,8,11,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step156980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156981⟩, step156982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156983⟩, True.intro⟩, step156984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77354 : Forces 14 118 12 [1,6,0,0,8,11,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125339
  decide +kernel

theorem step77355 : Forces 14 118 12 [1,6,0,0,8,0,10,11,4,0,9,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa40a51c992628f2c518828c2),(666,p 0x54a52468c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step77356 : Forces 14 118 12 [1,6,0,0,8,0,10,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step40326 : Forces 14 118 11 [1,6,0,0,8,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77352⟩, step77353⟩, True.intro⟩, step77354⟩, True.intro⟩, step77355⟩, True.intro⟩, step77356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40327 : Forces 14 118 11 [1,6,0,0,8,0,0,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40328 : Forces 14 118 11 [1,6,0,0,8,0,0,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21626 : Forces 14 118 10 [1,6,0,0,8,0,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40323⟩, step40324⟩, True.intro⟩, step40325⟩, step40326⟩, step40327⟩, True.intro⟩, step40328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21627 : Forces 14 118 10 [1,6,0,0,0,8,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step40329 : Forces 14 118 11 [1,6,9,0,0,8,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step77357 : Forces 14 118 12 [1,6,9,10,0,8,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step77358 : Forces 14 118 12 [1,6,9,10,11,8,0,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step77359 : Forces 14 118 12 [1,6,9,10,0,8,11,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step77360 : Forces 14 118 12 [1,6,9,10,0,8,0,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77361 : Forces 14 118 12 [1,6,9,10,0,8,0,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77362 : Forces 14 118 12 [1,6,9,10,0,8,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40330 : Forces 14 118 11 [1,6,9,10,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77358⟩, True.intro⟩, step77359⟩, step77360⟩, True.intro⟩, step77361⟩, step77362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77363 : Forces 14 118 12 [1,6,9,0,10,8,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step77364 : Forces 14 118 12 [1,6,9,11,10,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step125340 : Forces 14 118 13 [1,6,9,0,10,8,11,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125341 : Forces 14 118 13 [1,6,9,12,10,8,11,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd524a9483894184a0a),(476,p 0x1b6cd524a928389418420a),(477,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step125342 : Forces 14 118 13 [1,6,9,0,10,8,11,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125343 : Forces 14 118 13 [1,6,9,0,10,8,11,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125344 : Forces 14 118 13 [1,6,9,0,10,8,11,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77365 : Forces 14 118 12 [1,6,9,0,10,8,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125342⟩, True.intro⟩, step125343⟩, step125344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77366 : Forces 14 118 12 [1,6,9,0,10,8,0,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77367 : Forces 14 118 12 [1,6,9,0,10,8,0,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77368 : Forces 14 118 12 [1,6,9,0,10,8,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40331 : Forces 14 118 11 [1,6,9,0,10,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77364⟩, True.intro⟩, True.intro⟩, step77365⟩, step77366⟩, True.intro⟩, step77367⟩, step77368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77369 : Forces 14 118 12 [1,6,9,0,0,8,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step125345 : Forces 14 118 13 [1,6,9,11,0,8,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step125346 : Forces 14 118 13 [1,6,9,11,12,8,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step125347 : Forces 14 118 13 [1,6,9,11,0,8,10,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125348 : Forces 14 118 13 [1,6,9,11,0,8,10,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125349 : Forces 14 118 13 [1,6,9,11,0,8,10,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77370 : Forces 14 118 12 [1,6,9,11,0,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125346⟩, True.intro⟩, True.intro⟩, step125347⟩, True.intro⟩, step125348⟩, step125349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125350 : Forces 14 118 13 [1,6,9,0,11,8,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125351 : Forces 14 118 13 [1,6,9,12,11,8,10,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd524a9483894184a0a),(476,p 0x1b6cd524a928389418420a),(477,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step125352 : Forces 14 118 13 [1,6,9,0,11,8,10,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125353 : Forces 14 118 13 [1,6,9,0,11,8,10,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125354 : Forces 14 118 13 [1,6,9,0,11,8,10,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77371 : Forces 14 118 12 [1,6,9,0,11,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125352⟩, True.intro⟩, step125353⟩, step125354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77372 : Forces 14 118 12 [1,6,9,0,0,8,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77373 : Forces 14 118 12 [1,6,9,0,0,8,10,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77374 : Forces 14 118 12 [1,6,9,0,0,8,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40332 : Forces 14 118 11 [1,6,9,0,0,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77370⟩, step77371⟩, True.intro⟩, True.intro⟩, step77372⟩, True.intro⟩, step77373⟩, step77374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77375 : Forces 14 118 12 [1,6,9,0,0,8,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step125355 : Forces 14 118 13 [1,6,9,11,0,8,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step125356 : Forces 14 118 13 [1,6,9,11,12,8,0,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step125357 : Forces 14 118 13 [1,6,9,11,0,8,12,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step125358 : Forces 14 118 13 [1,6,9,11,0,8,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125359 : Forces 14 118 13 [1,6,9,11,0,8,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77376 : Forces 14 118 12 [1,6,9,11,0,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125356⟩, True.intro⟩, step125357⟩, True.intro⟩, True.intro⟩, step125358⟩, step125359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125360 : Forces 14 118 13 [1,6,9,0,11,8,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step125361 : Forces 14 118 13 [1,6,9,12,11,8,0,10,4,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520a92730939439c8),(257,p 0x6d529492639cc),(512,p 0x1b54a52439ce)] ?_
  decide +kernel

theorem step156985 : Forces 14 118 14 [1,6,9,0,11,8,12,10,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156986 : Forces 14 118 14 [1,6,9,13,11,8,12,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step156987 : Forces 14 118 14 [1,6,9,0,11,8,12,10,4,13,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step156988 : Forces 14 118 14 [1,6,9,0,11,8,12,10,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125362 : Forces 14 118 13 [1,6,9,0,11,8,12,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156987⟩, step156988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125363 : Forces 14 118 13 [1,6,9,0,11,8,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125364 : Forces 14 118 13 [1,6,9,0,11,8,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77377 : Forces 14 118 12 [1,6,9,0,11,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125361⟩, True.intro⟩, True.intro⟩, step125362⟩, True.intro⟩, True.intro⟩, step125363⟩, step125364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125365 : Forces 14 118 13 [1,6,9,0,0,8,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9029472278c41852082902),(2,p 0xdb6529229481e68841842082102),(2,p 0x1b294a1a2108)] ?_
  decide +kernel

theorem step125366 : Forces 14 118 13 [1,6,9,12,0,8,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step156989 : Forces 14 118 14 [1,6,9,0,12,8,11,10,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156990 : Forces 14 118 14 [1,6,9,13,12,8,11,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step156991 : Forces 14 118 14 [1,6,9,0,12,8,11,10,4,13,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step156992 : Forces 14 118 14 [1,6,9,0,12,8,11,10,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125367 : Forces 14 118 13 [1,6,9,0,12,8,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156991⟩, step156992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125368 : Forces 14 118 13 [1,6,9,0,0,8,11,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125369 : Forces 14 118 13 [1,6,9,0,0,8,11,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77378 : Forces 14 118 12 [1,6,9,0,0,8,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125366⟩, step125367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125368⟩, step125369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77379 : Forces 14 118 12 [1,6,9,0,0,8,0,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77380 : Forces 14 118 12 [1,6,9,0,0,8,0,10,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40333 : Forces 14 118 11 [1,6,9,0,0,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77376⟩, step77377⟩, True.intro⟩, step77378⟩, True.intro⟩, True.intro⟩, step77379⟩, step77380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77381 : Forces 14 118 12 [1,6,9,0,0,8,0,0,4,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step77382 : Forces 14 118 12 [1,6,9,11,0,8,0,0,4,10,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x366ad435692aa92730f18a40c51852882942),(185,p 0xd9ab50d5a4aaa49cc3c62902946),(556,p 0x4c739c294a)] ?_
  decide +kernel

theorem step125370 : Forces 14 118 13 [1,6,9,0,11,8,0,0,4,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step125371 : Forces 14 118 13 [1,6,9,12,11,8,0,0,4,10,0,3,2] [] Required := by
  refine priced 9999 [(377,p 0x366ad435692ea92730939439c8),(189,p 0x366ad435692ea92730839439c8),(189,p 0x1b356a1ab4954c939839ca),(188,p 0x1b356a18b4954c939839ca),(189,p 0xd5ac9a639cc),(189,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step156993 : Forces 14 118 14 [1,6,9,0,11,8,12,0,4,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156994 : Forces 14 118 14 [1,6,9,13,11,8,12,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab49729071483094144208),(469,p 0xd9ab50d5a4a948389418420a),(469,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step156995 : Forces 14 118 14 [1,6,9,0,11,8,12,13,4,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step156996 : Forces 14 118 14 [1,6,9,0,11,8,12,0,4,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125372 : Forces 14 118 13 [1,6,9,0,11,8,12,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step156993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156995⟩, True.intro⟩, True.intro⟩, step156996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125373 : Forces 14 118 13 [1,6,9,0,11,8,0,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125374 : Forces 14 118 13 [1,6,9,0,11,8,0,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77383 : Forces 14 118 12 [1,6,9,0,11,8,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step125370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125371⟩, True.intro⟩, True.intro⟩, step125372⟩, step125373⟩, True.intro⟩, True.intro⟩, step125374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125375 : Forces 14 118 13 [1,6,9,0,0,8,11,0,4,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step125376 : Forces 14 118 13 [1,6,9,12,0,8,11,0,4,10,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x1b356a1ab495290712830f18a40c51852882942),(185,p 0x6cd5a86ad254a41c4a0c3c62902946),(556,p 0x9420294a)] ?_
  decide +kernel

theorem step156997 : Forces 14 118 14 [1,6,9,0,12,8,11,0,4,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156998 : Forces 14 118 14 [1,6,9,13,12,8,11,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab49729071483094144208),(469,p 0xd9ab50d5a4a948389418420a),(469,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step156999 : Forces 14 118 14 [1,6,9,0,12,8,11,13,4,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step157000 : Forces 14 118 14 [1,6,9,0,12,8,11,0,4,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125377 : Forces 14 118 13 [1,6,9,0,12,8,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step156997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156999⟩, True.intro⟩, True.intro⟩, step157000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125378 : Forces 14 118 13 [1,6,9,0,0,8,11,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125379 : Forces 14 118 13 [1,6,9,0,0,8,11,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77384 : Forces 14 118 12 [1,6,9,0,0,8,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step125375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125376⟩, step125377⟩, True.intro⟩, True.intro⟩, step125378⟩, True.intro⟩, True.intro⟩, step125379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77385 : Forces 14 118 12 [1,6,9,0,0,8,0,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77386 : Forces 14 118 12 [1,6,9,0,0,8,0,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40334 : Forces 14 118 11 [1,6,9,0,0,8,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step77381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77382⟩, step77383⟩, True.intro⟩, step77384⟩, step77385⟩, True.intro⟩, True.intro⟩, step77386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40335 : Forces 14 118 11 [1,6,9,0,0,8,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21628 : Forces 14 118 10 [1,6,9,0,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40330⟩, step40331⟩, True.intro⟩, step40332⟩, step40333⟩, True.intro⟩, step40334⟩, step40335⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
