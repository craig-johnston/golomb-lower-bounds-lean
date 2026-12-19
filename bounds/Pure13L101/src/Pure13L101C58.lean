import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22816 : Forces 13 101 9 [1,2,0,0,6,0,7,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22817 : Forces 13 101 9 [1,2,8,0,6,0,7,0,0,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831468a41852082902),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step101558 : Forces 13 101 11 [1,2,0,8,6,0,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101559 : Forces 13 101 11 [1,2,10,8,6,0,7,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step166861 : Forces 13 101 12 [1,2,0,8,6,10,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step166862 : Forces 13 101 12 [1,2,11,8,6,10,7,0,0,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step253961 : Forces 13 101 13 [1,2,0,8,6,10,7,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253962 : Forces 13 101 13 [1,2,12,8,6,10,7,11,0,0,4,5] [] Required := by
  refine collision 1 5 5 8 28 ?_
  decide +kernel

theorem step253963 : Forces 13 101 13 [1,2,0,8,6,10,7,11,12,0,4,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step253964 : Forces 13 101 13 [1,2,0,8,6,10,7,11,0,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166863 : Forces 13 101 12 [1,2,0,8,6,10,7,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step253961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253963⟩, step253964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253965 : Forces 13 101 13 [1,2,0,8,6,10,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253966 : Forces 13 101 13 [1,2,12,8,6,10,7,0,11,0,4,5] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step253967 : Forces 13 101 13 [1,2,0,8,6,10,7,12,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step253968 : Forces 13 101 13 [1,2,0,8,6,10,7,0,11,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166864 : Forces 13 101 12 [1,2,0,8,6,10,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step253965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253967⟩, True.intro⟩, step253968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253969 : Forces 13 101 13 [1,2,0,8,6,10,7,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step253970 : Forces 13 101 13 [1,2,12,8,6,10,7,0,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349572 : Forces 13 101 14 [1,2,0,8,6,10,7,12,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349573 : Forces 13 101 14 [1,2,13,8,6,10,7,12,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349574 : Forces 13 101 14 [1,2,0,8,6,10,7,12,13,11,4,5] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step253971 : Forces 13 101 13 [1,2,0,8,6,10,7,12,0,11,4,5] [] Required := by
  refine splitGap ?_ step349572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253972 : Forces 13 101 13 [1,2,0,8,6,10,7,0,12,11,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step166865 : Forces 13 101 12 [1,2,0,8,6,10,7,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step253969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253971⟩, step253972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101560 : Forces 13 101 11 [1,2,0,8,6,10,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step166861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166863⟩, step166864⟩, step166865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166866 : Forces 13 101 12 [1,2,0,8,6,0,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166867 : Forces 13 101 12 [1,2,11,8,6,0,7,10,0,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step166868 : Forces 13 101 12 [1,2,0,8,6,11,7,10,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step253973 : Forces 13 101 13 [1,2,0,8,6,0,7,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253974 : Forces 13 101 13 [1,2,12,8,6,0,7,10,11,0,4,5] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step349575 : Forces 13 101 14 [1,2,0,8,6,12,7,10,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349576 : Forces 13 101 14 [1,2,13,8,6,12,7,10,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step349577 : Forces 13 101 14 [1,2,0,8,6,12,7,10,11,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step253975 : Forces 13 101 13 [1,2,0,8,6,12,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step349575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253976 : Forces 13 101 13 [1,2,0,8,6,0,7,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166869 : Forces 13 101 12 [1,2,0,8,6,0,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step253973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253974⟩, True.intro⟩, True.intro⟩, step253975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253977 : Forces 13 101 13 [1,2,0,8,6,0,7,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253978 : Forces 13 101 13 [1,2,12,8,6,0,7,10,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349578 : Forces 13 101 14 [1,2,0,8,6,12,7,10,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349579 : Forces 13 101 14 [1,2,13,8,6,12,7,10,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349580 : Forces 13 101 14 [1,2,0,8,6,12,7,10,13,11,4,5] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step253979 : Forces 13 101 13 [1,2,0,8,6,12,7,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step349578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349581 : Forces 13 101 14 [1,2,0,8,6,0,7,10,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349582 : Forces 13 101 14 [1,2,13,8,6,0,7,10,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349583 : Forces 13 101 14 [1,2,0,8,6,13,7,10,12,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step253980 : Forces 13 101 13 [1,2,0,8,6,0,7,10,12,11,4,5] [] Required := by
  refine splitGap ?_ step349581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349582⟩, True.intro⟩, True.intro⟩, step349583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166870 : Forces 13 101 12 [1,2,0,8,6,0,7,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step253977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253978⟩, True.intro⟩, True.intro⟩, step253979⟩, True.intro⟩, True.intro⟩, step253980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101561 : Forces 13 101 11 [1,2,0,8,6,0,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step166866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166867⟩, True.intro⟩, True.intro⟩, step166868⟩, True.intro⟩, True.intro⟩, step166869⟩, step166870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166871 : Forces 13 101 12 [1,2,0,8,6,0,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166872 : Forces 13 101 12 [1,2,11,8,6,0,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step253981 : Forces 13 101 13 [1,2,0,8,6,11,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253982 : Forces 13 101 13 [1,2,12,8,6,11,7,0,10,0,4,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step349584 : Forces 13 101 14 [1,2,0,8,6,11,7,12,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349585 : Forces 13 101 14 [1,2,13,8,6,11,7,12,10,0,4,5] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step349586 : Forces 13 101 14 [1,2,0,8,6,11,7,12,10,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step253983 : Forces 13 101 13 [1,2,0,8,6,11,7,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step349584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349587 : Forces 13 101 14 [1,2,0,8,6,11,7,0,10,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349588 : Forces 13 101 14 [1,2,13,8,6,11,7,0,10,12,4,5] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step349589 : Forces 13 101 14 [1,2,0,8,6,11,7,13,10,12,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step253984 : Forces 13 101 13 [1,2,0,8,6,11,7,0,10,12,4,5] [] Required := by
  refine splitGap ?_ step349587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166873 : Forces 13 101 12 [1,2,0,8,6,11,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step253981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253983⟩, True.intro⟩, step253984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253985 : Forces 13 101 13 [1,2,0,8,6,0,7,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253986 : Forces 13 101 13 [1,2,12,8,6,0,7,11,10,0,4,5] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step253987 : Forces 13 101 13 [1,2,0,8,6,12,7,11,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step253988 : Forces 13 101 13 [1,2,0,8,6,0,7,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166874 : Forces 13 101 12 [1,2,0,8,6,0,7,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step253985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253986⟩, True.intro⟩, True.intro⟩, step253987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253989 : Forces 13 101 13 [1,2,0,8,6,0,7,0,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253990 : Forces 13 101 13 [1,2,12,8,6,0,7,0,10,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step253991 : Forces 13 101 13 [1,2,0,8,6,12,7,0,10,11,4,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step349590 : Forces 13 101 14 [1,2,0,8,6,0,7,12,10,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349591 : Forces 13 101 14 [1,2,13,8,6,0,7,12,10,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349592 : Forces 13 101 14 [1,2,0,8,6,13,7,12,10,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step253992 : Forces 13 101 13 [1,2,0,8,6,0,7,12,10,11,4,5] [] Required := by
  refine splitGap ?_ step349590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349591⟩, True.intro⟩, True.intro⟩, step349592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166875 : Forces 13 101 12 [1,2,0,8,6,0,7,0,10,11,4,5] [] Required := by
  refine splitGap ?_ step253989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253990⟩, True.intro⟩, True.intro⟩, step253991⟩, True.intro⟩, step253992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101562 : Forces 13 101 11 [1,2,0,8,6,0,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step166871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166872⟩, True.intro⟩, True.intro⟩, step166873⟩, True.intro⟩, step166874⟩, True.intro⟩, step166875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101563 : Forces 13 101 11 [1,2,0,8,6,0,7,0,0,10,4,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step51258 : Forces 13 101 10 [1,2,0,8,6,0,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101559⟩, True.intro⟩, True.intro⟩, step101560⟩, True.intro⟩, step101561⟩, step101562⟩, step101563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22818 : Forces 13 101 9 [1,2,0,8,6,0,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51258
  decide +kernel

theorem step101564 : Forces 13 101 11 [1,2,0,0,6,8,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step101565 : Forces 13 101 11 [1,2,10,0,6,8,7,0,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x174c84202108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step166876 : Forces 13 101 12 [1,2,0,10,6,8,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step166877 : Forces 13 101 12 [1,2,11,10,6,8,7,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step253993 : Forces 13 101 13 [1,2,0,10,6,8,7,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253994 : Forces 13 101 13 [1,2,12,10,6,8,7,11,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step349593 : Forces 13 101 14 [1,2,0,10,6,8,7,11,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349594 : Forces 13 101 14 [1,2,13,10,6,8,7,11,12,0,4,5] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step450881 : Forces 13 101 20 [1,2,0,10,6,8,7,11,12,13,4,5] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450882 : Forces 13 101 20 [1,2,19,10,6,8,7,11,12,13,4,5] [] Required := by
  refine collision 0 3 9 12 22 ?_
  decide +kernel

theorem step450500 : Forces 13 101 19 [1,2,0,10,6,8,7,11,12,13,4,5] [] Required := by
  refine splitGap ?_ step450881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449271 : Forces 13 101 18 [1,2,0,10,6,8,7,11,12,13,4,5] [] Required := by
  refine advance 6 8 ?_ step450500
  decide +kernel

theorem step444556 : Forces 13 101 17 [1,2,0,10,6,8,7,11,12,13,4,5] [] Required := by
  refine advance 9 11 ?_ step449271
  decide +kernel

theorem step432291 : Forces 13 101 16 [1,2,0,10,6,8,7,11,12,13,4,5] [] Required := by
  refine advance 3 5 ?_ step444556
  decide +kernel

theorem step404191 : Forces 13 101 15 [1,2,0,10,6,8,7,11,12,13,4,5] [] Required := by
  refine advance 5 7 ?_ step432291
  decide +kernel

theorem step349595 : Forces 13 101 14 [1,2,0,10,6,8,7,11,12,13,4,5] [] Required := by
  refine advance 4 6 ?_ step404191
  decide +kernel

theorem step253995 : Forces 13 101 13 [1,2,0,10,6,8,7,11,12,0,4,5] [] Required := by
  refine splitGap ?_ step349593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253996 : Forces 13 101 13 [1,2,0,10,6,8,7,11,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step166878 : Forces 13 101 12 [1,2,0,10,6,8,7,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step253993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253995⟩, step253996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253997 : Forces 13 101 13 [1,2,0,10,6,8,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253998 : Forces 13 101 13 [1,2,12,10,6,8,7,0,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step349596 : Forces 13 101 14 [1,2,0,10,6,8,7,12,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349597 : Forces 13 101 14 [1,2,13,10,6,8,7,12,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step349598 : Forces 13 101 14 [1,2,0,10,6,8,7,12,11,13,4,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step253999 : Forces 13 101 13 [1,2,0,10,6,8,7,12,11,0,4,5] [] Required := by
  refine splitGap ?_ step349596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254000 : Forces 13 101 13 [1,2,0,10,6,8,7,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step166879 : Forces 13 101 12 [1,2,0,10,6,8,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step253997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253999⟩, True.intro⟩, step254000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166880 : Forces 13 101 12 [1,2,0,10,6,8,7,0,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101566 : Forces 13 101 11 [1,2,0,10,6,8,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step166876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166878⟩, step166879⟩, step166880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166881 : Forces 13 101 12 [1,2,0,0,6,8,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166882 : Forces 13 101 12 [1,2,11,0,6,8,7,10,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166883 : Forces 13 101 12 [1,2,0,11,6,8,7,10,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step166884 : Forces 13 101 12 [1,2,0,0,6,8,7,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step166885 : Forces 13 101 12 [1,2,0,0,6,8,7,10,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101567 : Forces 13 101 11 [1,2,0,0,6,8,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step166881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166882⟩, step166883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166884⟩, step166885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166886 : Forces 13 101 12 [1,2,0,0,6,8,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166887 : Forces 13 101 12 [1,2,11,0,6,8,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254001 : Forces 13 101 13 [1,2,0,11,6,8,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254002 : Forces 13 101 13 [1,2,12,11,6,8,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step349599 : Forces 13 101 14 [1,2,0,11,6,8,7,12,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349600 : Forces 13 101 14 [1,2,13,11,6,8,7,12,10,0,4,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step349601 : Forces 13 101 14 [1,2,0,11,6,8,7,12,10,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step254003 : Forces 13 101 13 [1,2,0,11,6,8,7,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step349599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254004 : Forces 13 101 13 [1,2,0,11,6,8,7,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step166888 : Forces 13 101 12 [1,2,0,11,6,8,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254003⟩, True.intro⟩, step254004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166889 : Forces 13 101 12 [1,2,0,0,6,8,7,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step166890 : Forces 13 101 12 [1,2,0,0,6,8,7,0,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101568 : Forces 13 101 11 [1,2,0,0,6,8,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step166886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166887⟩, step166888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166889⟩, True.intro⟩, step166890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101569 : Forces 13 101 11 [1,2,0,0,6,8,7,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step51259 : Forces 13 101 10 [1,2,0,0,6,8,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101565⟩, step101566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101567⟩, step101568⟩, step101569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22819 : Forces 13 101 9 [1,2,0,0,6,8,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51259
  decide +kernel

theorem step101570 : Forces 13 101 11 [1,2,0,0,6,0,7,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101571 : Forces 13 101 11 [1,2,10,0,6,0,7,8,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step166891 : Forces 13 101 12 [1,2,0,10,6,0,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166892 : Forces 13 101 12 [1,2,11,10,6,0,7,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step254005 : Forces 13 101 13 [1,2,0,10,6,11,7,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254006 : Forces 13 101 13 [1,2,12,10,6,11,7,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step254007 : Forces 13 101 13 [1,2,0,10,6,11,7,8,12,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254008 : Forces 13 101 13 [1,2,0,10,6,11,7,8,0,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166893 : Forces 13 101 12 [1,2,0,10,6,11,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step254005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254007⟩, step254008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254009 : Forces 13 101 13 [1,2,0,10,6,0,7,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254010 : Forces 13 101 13 [1,2,12,10,6,0,7,8,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step254011 : Forces 13 101 13 [1,2,0,10,6,12,7,8,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step254012 : Forces 13 101 13 [1,2,0,10,6,0,7,8,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166894 : Forces 13 101 12 [1,2,0,10,6,0,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254010⟩, True.intro⟩, True.intro⟩, step254011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166895 : Forces 13 101 12 [1,2,0,10,6,0,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101572 : Forces 13 101 11 [1,2,0,10,6,0,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step166891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166892⟩, True.intro⟩, True.intro⟩, step166893⟩, True.intro⟩, True.intro⟩, step166894⟩, step166895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166896 : Forces 13 101 12 [1,2,0,0,6,10,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166897 : Forces 13 101 12 [1,2,11,0,6,10,7,8,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step166898 : Forces 13 101 12 [1,2,0,11,6,10,7,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step254013 : Forces 13 101 13 [1,2,0,0,6,10,7,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254014 : Forces 13 101 13 [1,2,12,0,6,10,7,8,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step254015 : Forces 13 101 13 [1,2,0,12,6,10,7,8,11,0,4,5] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step254016 : Forces 13 101 13 [1,2,0,0,6,10,7,8,11,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166899 : Forces 13 101 12 [1,2,0,0,6,10,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254014⟩, step254015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166900 : Forces 13 101 12 [1,2,0,0,6,10,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101573 : Forces 13 101 11 [1,2,0,0,6,10,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step166896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166897⟩, step166898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166899⟩, step166900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166901 : Forces 13 101 12 [1,2,0,0,6,0,7,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step254017 : Forces 13 101 13 [1,2,11,0,6,0,7,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step254018 : Forces 13 101 13 [1,2,11,12,6,0,7,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254019 : Forces 13 101 13 [1,2,11,0,6,12,7,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254020 : Forces 13 101 13 [1,2,11,0,6,0,7,8,10,12,4,5] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step166902 : Forces 13 101 12 [1,2,11,0,6,0,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step254017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254018⟩, True.intro⟩, step254019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254021 : Forces 13 101 13 [1,2,0,11,6,0,7,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254022 : Forces 13 101 13 [1,2,12,11,6,0,7,8,10,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step254023 : Forces 13 101 13 [1,2,0,11,6,12,7,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254024 : Forces 13 101 13 [1,2,0,11,6,0,7,8,10,12,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step166903 : Forces 13 101 12 [1,2,0,11,6,0,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step254021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254022⟩, True.intro⟩, True.intro⟩, step254023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166904 : Forces 13 101 12 [1,2,0,0,6,11,7,8,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166905 : Forces 13 101 12 [1,2,0,0,6,0,7,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101574 : Forces 13 101 11 [1,2,0,0,6,0,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step166901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166902⟩, step166903⟩, True.intro⟩, step166904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166906 : Forces 13 101 12 [1,2,0,0,6,0,7,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166907 : Forces 13 101 12 [1,2,11,0,6,0,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step254025 : Forces 13 101 13 [1,2,0,11,6,0,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254026 : Forces 13 101 13 [1,2,12,11,6,0,7,8,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254027 : Forces 13 101 13 [1,2,0,11,6,12,7,8,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step254028 : Forces 13 101 13 [1,2,0,11,6,0,7,8,12,10,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step166908 : Forces 13 101 12 [1,2,0,11,6,0,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step254025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254026⟩, True.intro⟩, True.intro⟩, step254027⟩, True.intro⟩, True.intro⟩, step254028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254029 : Forces 13 101 13 [1,2,0,0,6,11,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step254030 : Forces 13 101 13 [1,2,12,0,6,11,7,8,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254031 : Forces 13 101 13 [1,2,0,12,6,11,7,8,0,10,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step254032 : Forces 13 101 13 [1,2,0,0,6,11,7,8,12,10,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step166909 : Forces 13 101 12 [1,2,0,0,6,11,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step254029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254030⟩, step254031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166910 : Forces 13 101 12 [1,2,0,0,6,0,7,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101575 : Forces 13 101 11 [1,2,0,0,6,0,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step166906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166907⟩, step166908⟩, True.intro⟩, step166909⟩, True.intro⟩, True.intro⟩, step166910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51260 : Forces 13 101 10 [1,2,0,0,6,0,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101571⟩, step101572⟩, True.intro⟩, step101573⟩, True.intro⟩, True.intro⟩, step101574⟩, step101575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22820 : Forces 13 101 9 [1,2,0,0,6,0,7,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51260
  decide +kernel

theorem step101576 : Forces 13 101 11 [1,2,0,0,6,0,7,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step166911 : Forces 13 101 12 [1,2,10,0,6,0,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step166912 : Forces 13 101 12 [1,2,10,11,6,0,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step404192 : Forces 13 101 15 [1,2,10,0,6,11,7,0,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404193 : Forces 13 101 15 [1,2,10,14,6,11,7,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step432292 : Forces 13 101 16 [1,2,10,0,6,11,7,14,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432293 : Forces 13 101 16 [1,2,10,15,6,11,7,14,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step432294 : Forces 13 101 16 [1,2,10,0,6,11,7,14,8,15,4,5] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step404194 : Forces 13 101 15 [1,2,10,0,6,11,7,14,8,0,4,5] [] Required := by
  refine splitGap ?_ step432292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404195 : Forces 13 101 15 [1,2,10,0,6,11,7,0,8,14,4,5] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step349602 : Forces 13 101 14 [1,2,10,0,6,11,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step404192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404194⟩, True.intro⟩, step404195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254033 : Forces 13 101 13 [1,2,10,0,6,11,7,0,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step349602
  decide +kernel

theorem step166913 : Forces 13 101 12 [1,2,10,0,6,11,7,0,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step254033
  decide +kernel

theorem step404196 : Forces 13 101 15 [1,2,10,0,6,0,7,11,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404197 : Forces 13 101 15 [1,2,10,14,6,0,7,11,8,0,4,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step432295 : Forces 13 101 16 [1,2,10,0,6,14,7,11,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432296 : Forces 13 101 16 [1,2,10,15,6,14,7,11,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step432297 : Forces 13 101 16 [1,2,10,0,6,14,7,11,8,15,4,5] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step404198 : Forces 13 101 15 [1,2,10,0,6,14,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step432295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404199 : Forces 13 101 15 [1,2,10,0,6,0,7,11,8,14,4,5] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step349603 : Forces 13 101 14 [1,2,10,0,6,0,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step404196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404197⟩, True.intro⟩, step404198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254034 : Forces 13 101 13 [1,2,10,0,6,0,7,11,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step349603
  decide +kernel

theorem step166914 : Forces 13 101 12 [1,2,10,0,6,0,7,11,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step254034
  decide +kernel

theorem step166915 : Forces 13 101 12 [1,2,10,0,6,0,7,0,8,11,4,5] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step101577 : Forces 13 101 11 [1,2,10,0,6,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166912⟩, True.intro⟩, step166913⟩, True.intro⟩, step166914⟩, True.intro⟩, step166915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166916 : Forces 13 101 12 [1,2,0,10,6,0,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166917 : Forces 13 101 12 [1,2,11,10,6,0,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step254035 : Forces 13 101 13 [1,2,0,10,6,11,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254036 : Forces 13 101 13 [1,2,12,10,6,11,7,0,8,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step254037 : Forces 13 101 13 [1,2,0,10,6,11,7,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254038 : Forces 13 101 13 [1,2,0,10,6,11,7,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166918 : Forces 13 101 12 [1,2,0,10,6,11,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254037⟩, True.intro⟩, step254038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254039 : Forces 13 101 13 [1,2,0,10,6,0,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254040 : Forces 13 101 13 [1,2,12,10,6,0,7,11,8,0,4,5] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c83143988),(666,p 0x3262924473143188)] ?_
  decide +kernel

theorem step254041 : Forces 13 101 13 [1,2,0,10,6,12,7,11,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step254042 : Forces 13 101 13 [1,2,0,10,6,0,7,11,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166919 : Forces 13 101 12 [1,2,0,10,6,0,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254040⟩, True.intro⟩, True.intro⟩, step254041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254043 : Forces 13 101 13 [1,2,0,10,6,0,7,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step254044 : Forces 13 101 13 [1,2,12,10,6,0,7,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254045 : Forces 13 101 13 [1,2,0,10,6,12,7,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step254046 : Forces 13 101 13 [1,2,0,10,6,0,7,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step166920 : Forces 13 101 12 [1,2,0,10,6,0,7,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step254043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254044⟩, True.intro⟩, True.intro⟩, step254045⟩, True.intro⟩, step254046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101578 : Forces 13 101 11 [1,2,0,10,6,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166917⟩, True.intro⟩, True.intro⟩, step166918⟩, True.intro⟩, step166919⟩, True.intro⟩, step166920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166921 : Forces 13 101 12 [1,2,0,0,6,10,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step254047 : Forces 13 101 13 [1,2,11,0,6,10,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step254048 : Forces 13 101 13 [1,2,11,12,6,10,7,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step432298 : Forces 13 101 16 [1,2,11,0,6,10,7,12,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432299 : Forces 13 101 16 [1,2,11,15,6,10,7,12,8,0,4,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step432300 : Forces 13 101 16 [1,2,11,0,6,10,7,12,8,15,4,5] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step404200 : Forces 13 101 15 [1,2,11,0,6,10,7,12,8,0,4,5] [] Required := by
  refine splitGap ?_ step432298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349604 : Forces 13 101 14 [1,2,11,0,6,10,7,12,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step404200
  decide +kernel

theorem step254049 : Forces 13 101 13 [1,2,11,0,6,10,7,12,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step349604
  decide +kernel

theorem step254050 : Forces 13 101 13 [1,2,11,0,6,10,7,0,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166922 : Forces 13 101 12 [1,2,11,0,6,10,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254049⟩, True.intro⟩, step254050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166923 : Forces 13 101 12 [1,2,0,11,6,10,7,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step254051 : Forces 13 101 13 [1,2,0,0,6,10,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step349605 : Forces 13 101 14 [1,2,12,0,6,10,7,11,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step349606 : Forces 13 101 14 [1,2,12,13,6,10,7,11,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step349607 : Forces 13 101 14 [1,2,12,0,6,10,7,11,8,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step254052 : Forces 13 101 13 [1,2,12,0,6,10,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step349605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step349606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254053 : Forces 13 101 13 [1,2,0,12,6,10,7,11,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254054 : Forces 13 101 13 [1,2,0,0,6,10,7,11,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166924 : Forces 13 101 12 [1,2,0,0,6,10,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254052⟩, step254053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166925 : Forces 13 101 12 [1,2,0,0,6,10,7,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step101579 : Forces 13 101 11 [1,2,0,0,6,10,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166922⟩, step166923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166924⟩, True.intro⟩, step166925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166926 : Forces 13 101 12 [1,2,0,0,6,0,7,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step254055 : Forces 13 101 13 [1,2,11,0,6,0,7,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step254056 : Forces 13 101 13 [1,2,11,12,6,0,7,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254057 : Forces 13 101 13 [1,2,11,0,6,12,7,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254058 : Forces 13 101 13 [1,2,11,0,6,0,7,10,8,12,4,5] [] Required := by
  refine priced 9999 [(909,p 0x44831468a41852082902),(909,p 0x3c73142908)] ?_
  decide +kernel

theorem step166927 : Forces 13 101 12 [1,2,11,0,6,0,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step254055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254056⟩, True.intro⟩, step254057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166928 : Forces 13 101 12 [1,2,0,11,6,0,7,10,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step166929 : Forces 13 101 12 [1,2,0,0,6,11,7,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166930 : Forces 13 101 12 [1,2,0,0,6,0,7,10,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101580 : Forces 13 101 11 [1,2,0,0,6,0,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step166926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166927⟩, step166928⟩, True.intro⟩, step166929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166931 : Forces 13 101 12 [1,2,0,0,6,0,7,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step166932 : Forces 13 101 12 [1,2,11,0,6,0,7,0,8,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step254059 : Forces 13 101 13 [1,2,0,11,6,0,7,0,8,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step254060 : Forces 13 101 13 [1,2,12,11,6,0,7,0,8,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254061 : Forces 13 101 13 [1,2,0,11,6,12,7,0,8,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step254062 : Forces 13 101 13 [1,2,0,11,6,0,7,12,8,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166933 : Forces 13 101 12 [1,2,0,11,6,0,7,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step254059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254060⟩, True.intro⟩, True.intro⟩, step254061⟩, True.intro⟩, step254062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166934 : Forces 13 101 12 [1,2,0,0,6,11,7,0,8,10,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step166935 : Forces 13 101 12 [1,2,0,0,6,0,7,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101581 : Forces 13 101 11 [1,2,0,0,6,0,7,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step166931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166932⟩, step166933⟩, True.intro⟩, step166934⟩, True.intro⟩, step166935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51261 : Forces 13 101 10 [1,2,0,0,6,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101577⟩, step101578⟩, True.intro⟩, step101579⟩, True.intro⟩, step101580⟩, True.intro⟩, step101581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22821 : Forces 13 101 9 [1,2,0,0,6,0,7,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51261
  decide +kernel

theorem step101582 : Forces 13 101 11 [1,2,0,0,6,0,7,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step101583 : Forces 13 101 11 [1,2,10,0,6,0,7,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step166936 : Forces 13 101 12 [1,2,0,10,6,0,7,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166937 : Forces 13 101 12 [1,2,11,10,6,0,7,0,0,8,4,5] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step166938 : Forces 13 101 12 [1,2,0,10,6,11,7,0,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step349608 : Forces 13 101 14 [1,2,0,10,6,0,7,11,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349609 : Forces 13 101 14 [1,2,13,10,6,0,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step404201 : Forces 13 101 15 [1,2,0,10,6,13,7,11,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404202 : Forces 13 101 15 [1,2,14,10,6,13,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404203 : Forces 13 101 15 [1,2,0,10,6,13,7,11,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step349610 : Forces 13 101 14 [1,2,0,10,6,13,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step404201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404204 : Forces 13 101 15 [1,2,0,10,6,0,7,11,13,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step404205 : Forces 13 101 15 [1,2,14,10,6,0,7,11,13,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404206 : Forces 13 101 15 [1,2,0,10,6,14,7,11,13,8,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step349611 : Forces 13 101 14 [1,2,0,10,6,0,7,11,13,8,4,5] [] Required := by
  refine splitGap ?_ step404204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404205⟩, True.intro⟩, True.intro⟩, step404206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254063 : Forces 13 101 13 [1,2,0,10,6,0,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step349608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349609⟩, True.intro⟩, True.intro⟩, step349610⟩, True.intro⟩, True.intro⟩, step349611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166939 : Forces 13 101 12 [1,2,0,10,6,0,7,11,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254063
  decide +kernel

theorem step349612 : Forces 13 101 14 [1,2,0,10,6,0,7,0,11,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step349613 : Forces 13 101 14 [1,2,13,10,6,0,7,0,11,8,4,5] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step349614 : Forces 13 101 14 [1,2,0,10,6,13,7,0,11,8,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step404207 : Forces 13 101 15 [1,2,0,10,6,0,7,13,11,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step404208 : Forces 13 101 15 [1,2,14,10,6,0,7,13,11,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404209 : Forces 13 101 15 [1,2,0,10,6,14,7,13,11,8,4,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step349615 : Forces 13 101 14 [1,2,0,10,6,0,7,13,11,8,4,5] [] Required := by
  refine splitGap ?_ step404207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404208⟩, True.intro⟩, True.intro⟩, step404209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254064 : Forces 13 101 13 [1,2,0,10,6,0,7,0,11,8,4,5] [] Required := by
  refine splitGap ?_ step349612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349613⟩, True.intro⟩, True.intro⟩, step349614⟩, True.intro⟩, step349615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166940 : Forces 13 101 12 [1,2,0,10,6,0,7,0,11,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254064
  decide +kernel

theorem step101584 : Forces 13 101 11 [1,2,0,10,6,0,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step166936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166937⟩, True.intro⟩, True.intro⟩, step166938⟩, True.intro⟩, step166939⟩, step166940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101585 : Forces 13 101 11 [1,2,0,0,6,10,7,0,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step101586 : Forces 13 101 11 [1,2,0,0,6,0,7,10,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step166941 : Forces 13 101 12 [1,2,0,0,6,0,7,0,10,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step166942 : Forces 13 101 12 [1,2,11,0,6,0,7,0,10,8,4,5] [] Required := by
  refine priced 10003 [(230,p 0x324a0e3c731468c41852082902),(115,p 0x324a0e3c731468a41852082902),(230,p 0x26420e3c731468a41852082902),(2299,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step166943 : Forces 13 101 12 [1,2,0,11,6,0,7,0,10,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step166944 : Forces 13 101 12 [1,2,0,0,6,11,7,0,10,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step166945 : Forces 13 101 12 [1,2,0,0,6,0,7,11,10,8,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step101587 : Forces 13 101 11 [1,2,0,0,6,0,7,0,10,8,4,5] [] Required := by
  refine splitGap ?_ step166941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166942⟩, step166943⟩, True.intro⟩, step166944⟩, True.intro⟩, step166945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51262 : Forces 13 101 10 [1,2,0,0,6,0,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101583⟩, step101584⟩, True.intro⟩, step101585⟩, True.intro⟩, step101586⟩, step101587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22822 : Forces 13 101 9 [1,2,0,0,6,0,7,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51262
  decide +kernel

theorem step10633 : Forces 13 101 8 [1,2,0,0,6,0,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22817⟩, step22818⟩, True.intro⟩, step22819⟩, True.intro⟩, step22820⟩, step22821⟩, step22822⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
