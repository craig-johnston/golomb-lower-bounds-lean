import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96864 : Forces 13 101 10 [3,1,0,6,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96865 : Forces 13 101 10 [3,1,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step161922 : Forces 13 101 11 [3,1,0,6,9,8,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step161923 : Forces 13 101 11 [3,1,10,6,9,8,0,0,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step246961 : Forces 13 101 12 [3,1,0,6,9,8,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step246962 : Forces 13 101 12 [3,1,11,6,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step343145 : Forces 13 101 13 [3,1,0,6,9,8,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343146 : Forces 13 101 13 [3,1,12,6,9,8,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step343147 : Forces 13 101 13 [3,1,0,6,9,8,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343148 : Forces 13 101 13 [3,1,0,6,9,8,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step246963 : Forces 13 101 12 [3,1,0,6,9,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343147⟩, step343148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343149 : Forces 13 101 13 [3,1,0,6,9,8,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343150 : Forces 13 101 13 [3,1,12,6,9,8,10,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step343151 : Forces 13 101 13 [3,1,0,6,9,8,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343152 : Forces 13 101 13 [3,1,0,6,9,8,10,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step246964 : Forces 13 101 12 [3,1,0,6,9,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343151⟩, True.intro⟩, step343152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246965 : Forces 13 101 12 [3,1,0,6,9,8,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step161924 : Forces 13 101 11 [3,1,0,6,9,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step246961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246963⟩, step246964⟩, step246965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246966 : Forces 13 101 12 [3,1,0,6,9,8,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step246967 : Forces 13 101 12 [3,1,11,6,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step343153 : Forces 13 101 13 [3,1,0,6,9,8,11,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343154 : Forces 13 101 13 [3,1,12,6,9,8,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step401086 : Forces 13 101 14 [3,1,0,6,9,8,11,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401087 : Forces 13 101 14 [3,1,13,6,9,8,11,10,12,0,5,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step430977 : Forces 13 101 15 [3,1,0,6,9,8,11,10,12,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step430978 : Forces 13 101 15 [3,1,14,6,9,8,11,10,12,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step401088 : Forces 13 101 14 [3,1,0,6,9,8,11,10,12,13,5,2] [] Required := by
  refine splitGap ?_ step430977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343155 : Forces 13 101 13 [3,1,0,6,9,8,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343156 : Forces 13 101 13 [3,1,0,6,9,8,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step246968 : Forces 13 101 12 [3,1,0,6,9,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step343153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343155⟩, step343156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343157 : Forces 13 101 13 [3,1,0,6,9,8,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343158 : Forces 13 101 13 [3,1,12,6,9,8,0,10,11,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step401089 : Forces 13 101 14 [3,1,0,6,9,8,12,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401090 : Forces 13 101 14 [3,1,13,6,9,8,12,10,11,0,5,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step401091 : Forces 13 101 14 [3,1,0,6,9,8,12,10,11,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343159 : Forces 13 101 13 [3,1,0,6,9,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343160 : Forces 13 101 13 [3,1,0,6,9,8,0,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step246969 : Forces 13 101 12 [3,1,0,6,9,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343159⟩, True.intro⟩, True.intro⟩, step343160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343161 : Forces 13 101 13 [3,1,0,6,9,8,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343162 : Forces 13 101 13 [3,1,12,6,9,8,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step401092 : Forces 13 101 14 [3,1,0,6,9,8,12,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401093 : Forces 13 101 14 [3,1,13,6,9,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step401094 : Forces 13 101 14 [3,1,0,6,9,8,12,10,13,11,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step343163 : Forces 13 101 13 [3,1,0,6,9,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step401092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343164 : Forces 13 101 13 [3,1,0,6,9,8,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step246970 : Forces 13 101 12 [3,1,0,6,9,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step343161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343163⟩, True.intro⟩, step343164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161925 : Forces 13 101 11 [3,1,0,6,9,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step246966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246968⟩, True.intro⟩, step246969⟩, step246970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246971 : Forces 13 101 12 [3,1,0,6,9,8,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246972 : Forces 13 101 12 [3,1,11,6,9,8,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step343165 : Forces 13 101 13 [3,1,0,6,9,8,11,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343166 : Forces 13 101 13 [3,1,12,6,9,8,11,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step343167 : Forces 13 101 13 [3,1,0,6,9,8,11,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step343168 : Forces 13 101 13 [3,1,0,6,9,8,11,0,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step246973 : Forces 13 101 12 [3,1,0,6,9,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step343165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343167⟩, True.intro⟩, step343168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343169 : Forces 13 101 13 [3,1,0,6,9,8,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343170 : Forces 13 101 13 [3,1,12,6,9,8,0,11,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step343171 : Forces 13 101 13 [3,1,0,6,9,8,12,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step343172 : Forces 13 101 13 [3,1,0,6,9,8,0,11,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step246974 : Forces 13 101 12 [3,1,0,6,9,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343171⟩, True.intro⟩, True.intro⟩, step343172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343173 : Forces 13 101 13 [3,1,0,6,9,8,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step343174 : Forces 13 101 13 [3,1,12,6,9,8,0,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step401095 : Forces 13 101 14 [3,1,0,6,9,8,12,0,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401096 : Forces 13 101 14 [3,1,13,6,9,8,12,0,10,11,5,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step401097 : Forces 13 101 14 [3,1,0,6,9,8,12,13,10,11,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343175 : Forces 13 101 13 [3,1,0,6,9,8,12,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step401095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401098 : Forces 13 101 14 [3,1,0,6,9,8,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401099 : Forces 13 101 14 [3,1,13,6,9,8,0,12,10,11,5,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step401100 : Forces 13 101 14 [3,1,0,6,9,8,13,12,10,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step343176 : Forces 13 101 13 [3,1,0,6,9,8,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246975 : Forces 13 101 12 [3,1,0,6,9,8,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343175⟩, step343176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161926 : Forces 13 101 11 [3,1,0,6,9,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step246971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246973⟩, step246974⟩, True.intro⟩, step246975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161927 : Forces 13 101 11 [3,1,0,6,9,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step96866 : Forces 13 101 10 [3,1,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step161922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161924⟩, step161925⟩, step161926⟩, step161927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161928 : Forces 13 101 11 [3,1,0,6,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step161929 : Forces 13 101 11 [3,1,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step246976 : Forces 13 101 12 [3,1,0,6,10,8,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step246977 : Forces 13 101 12 [3,1,11,6,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step343177 : Forces 13 101 13 [3,1,0,6,10,8,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343178 : Forces 13 101 13 [3,1,12,6,10,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step401101 : Forces 13 101 14 [3,1,0,6,10,8,9,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401102 : Forces 13 101 14 [3,1,13,6,10,8,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step401103 : Forces 13 101 14 [3,1,0,6,10,8,9,11,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343179 : Forces 13 101 13 [3,1,0,6,10,8,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step401101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343180 : Forces 13 101 13 [3,1,0,6,10,8,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step246978 : Forces 13 101 12 [3,1,0,6,10,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343179⟩, step343180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343181 : Forces 13 101 13 [3,1,0,6,10,8,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343182 : Forces 13 101 13 [3,1,12,6,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step401104 : Forces 13 101 14 [3,1,0,6,10,8,9,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401105 : Forces 13 101 14 [3,1,13,6,10,8,9,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step401106 : Forces 13 101 14 [3,1,0,6,10,8,9,12,11,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step343183 : Forces 13 101 13 [3,1,0,6,10,8,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343184 : Forces 13 101 13 [3,1,0,6,10,8,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step246979 : Forces 13 101 12 [3,1,0,6,10,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343183⟩, True.intro⟩, step343184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246980 : Forces 13 101 12 [3,1,0,6,10,8,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step161930 : Forces 13 101 11 [3,1,0,6,10,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step246976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246978⟩, step246979⟩, step246980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246981 : Forces 13 101 12 [3,1,0,6,0,8,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step246982 : Forces 13 101 12 [3,1,11,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step246983 : Forces 13 101 12 [3,1,0,6,11,8,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step343185 : Forces 13 101 13 [3,1,0,6,0,8,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343186 : Forces 13 101 13 [3,1,12,6,0,8,9,10,11,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step401107 : Forces 13 101 14 [3,1,0,6,12,8,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401108 : Forces 13 101 14 [3,1,13,6,12,8,9,10,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step401109 : Forces 13 101 14 [3,1,0,6,12,8,9,10,11,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step343187 : Forces 13 101 13 [3,1,0,6,12,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343188 : Forces 13 101 13 [3,1,0,6,0,8,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step246984 : Forces 13 101 12 [3,1,0,6,0,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343186⟩, True.intro⟩, step343187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343189 : Forces 13 101 13 [3,1,0,6,0,8,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343190 : Forces 13 101 13 [3,1,12,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343191 : Forces 13 101 13 [3,1,0,6,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step401110 : Forces 13 101 14 [3,1,0,6,0,8,9,10,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401111 : Forces 13 101 14 [3,1,13,6,0,8,9,10,12,11,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step401112 : Forces 13 101 14 [3,1,0,6,13,8,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step343192 : Forces 13 101 13 [3,1,0,6,0,8,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step401110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401111⟩, True.intro⟩, step401112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246985 : Forces 13 101 12 [3,1,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step343189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343190⟩, True.intro⟩, step343191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161931 : Forces 13 101 11 [3,1,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step246981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246982⟩, True.intro⟩, step246983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246984⟩, step246985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246986 : Forces 13 101 12 [3,1,0,6,0,8,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step246987 : Forces 13 101 12 [3,1,11,6,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step246988 : Forces 13 101 12 [3,1,0,6,11,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step343193 : Forces 13 101 13 [3,1,0,6,0,8,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343194 : Forces 13 101 13 [3,1,12,6,0,8,9,11,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step343195 : Forces 13 101 13 [3,1,0,6,12,8,9,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step343196 : Forces 13 101 13 [3,1,0,6,0,8,9,11,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step246989 : Forces 13 101 12 [3,1,0,6,0,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343194⟩, True.intro⟩, step343195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343197 : Forces 13 101 13 [3,1,0,6,0,8,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343198 : Forces 13 101 13 [3,1,12,6,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343199 : Forces 13 101 13 [3,1,0,6,12,8,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step343200 : Forces 13 101 13 [3,1,0,6,0,8,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step246990 : Forces 13 101 12 [3,1,0,6,0,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343198⟩, True.intro⟩, step343199⟩, True.intro⟩, True.intro⟩, step343200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161932 : Forces 13 101 11 [3,1,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step246986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246987⟩, True.intro⟩, step246988⟩, True.intro⟩, True.intro⟩, step246989⟩, True.intro⟩, step246990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161933 : Forces 13 101 11 [3,1,0,6,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96867 : Forces 13 101 10 [3,1,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step161928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161929⟩, True.intro⟩, step161930⟩, True.intro⟩, True.intro⟩, step161931⟩, step161932⟩, step161933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161934 : Forces 13 101 11 [3,1,0,6,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161935 : Forces 13 101 11 [3,1,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step246991 : Forces 13 101 12 [3,1,0,6,10,8,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step246992 : Forces 13 101 12 [3,1,11,6,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step343201 : Forces 13 101 13 [3,1,0,6,10,8,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343202 : Forces 13 101 13 [3,1,12,6,10,8,11,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step401113 : Forces 13 101 14 [3,1,0,6,10,8,11,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401114 : Forces 13 101 14 [3,1,13,6,10,8,11,9,12,0,5,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step401115 : Forces 13 101 14 [3,1,0,6,10,8,11,9,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343203 : Forces 13 101 13 [3,1,0,6,10,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step401113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343204 : Forces 13 101 13 [3,1,0,6,10,8,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step246993 : Forces 13 101 12 [3,1,0,6,10,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step343201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343203⟩, step343204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343205 : Forces 13 101 13 [3,1,0,6,10,8,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343206 : Forces 13 101 13 [3,1,12,6,10,8,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step343207 : Forces 13 101 13 [3,1,0,6,10,8,12,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step401116 : Forces 13 101 14 [3,1,0,6,10,8,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401117 : Forces 13 101 14 [3,1,13,6,10,8,0,9,11,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step401118 : Forces 13 101 14 [3,1,0,6,10,8,13,9,11,12,5,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step343208 : Forces 13 101 13 [3,1,0,6,10,8,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246994 : Forces 13 101 12 [3,1,0,6,10,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343207⟩, True.intro⟩, True.intro⟩, step343208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246995 : Forces 13 101 12 [3,1,0,6,10,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step161936 : Forces 13 101 11 [3,1,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step246991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246993⟩, True.intro⟩, step246994⟩, step246995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246996 : Forces 13 101 12 [3,1,0,6,0,8,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step246997 : Forces 13 101 12 [3,1,11,6,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step246998 : Forces 13 101 12 [3,1,0,6,11,8,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step343209 : Forces 13 101 13 [3,1,0,6,0,8,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343210 : Forces 13 101 13 [3,1,12,6,0,8,10,9,11,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step343211 : Forces 13 101 13 [3,1,0,6,12,8,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step343212 : Forces 13 101 13 [3,1,0,6,0,8,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step246999 : Forces 13 101 12 [3,1,0,6,0,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step343209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343210⟩, True.intro⟩, step343211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247000 : Forces 13 101 12 [3,1,0,6,0,8,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step161937 : Forces 13 101 11 [3,1,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step246996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246997⟩, True.intro⟩, step246998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246999⟩, step247000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247001 : Forces 13 101 12 [3,1,0,6,0,8,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247002 : Forces 13 101 12 [3,1,11,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0xc98a48c520a9273111ca40c51862883142),(1363,p 0xc94a49120e61a2948)] ?_
  decide +kernel

theorem step247003 : Forces 13 101 12 [3,1,0,6,11,8,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step247004 : Forces 13 101 12 [3,1,0,6,0,8,11,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step343213 : Forces 13 101 13 [3,1,0,6,0,8,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343214 : Forces 13 101 13 [3,1,12,6,0,8,0,9,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343215 : Forces 13 101 13 [3,1,0,6,12,8,0,9,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step343216 : Forces 13 101 13 [3,1,0,6,0,8,12,9,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247005 : Forces 13 101 12 [3,1,0,6,0,8,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step343213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343214⟩, True.intro⟩, step343215⟩, True.intro⟩, step343216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161938 : Forces 13 101 11 [3,1,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step247001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247002⟩, True.intro⟩, step247003⟩, True.intro⟩, step247004⟩, True.intro⟩, True.intro⟩, step247005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247006 : Forces 13 101 12 [3,1,0,6,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247007 : Forces 13 101 12 [3,1,11,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step247008 : Forces 13 101 12 [3,1,0,6,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step343217 : Forces 13 101 13 [3,1,0,6,0,8,11,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343218 : Forces 13 101 13 [3,1,12,6,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step343219 : Forces 13 101 13 [3,1,0,6,12,8,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step401119 : Forces 13 101 14 [3,1,0,6,0,8,11,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401120 : Forces 13 101 14 [3,1,13,6,0,8,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401121 : Forces 13 101 14 [3,1,0,6,13,8,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step343220 : Forces 13 101 13 [3,1,0,6,0,8,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step401119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401120⟩, True.intro⟩, step401121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247009 : Forces 13 101 12 [3,1,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step343217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343218⟩, True.intro⟩, step343219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343221 : Forces 13 101 13 [3,1,0,6,0,8,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343222 : Forces 13 101 13 [3,1,12,6,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c939878c520528c2944),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step343223 : Forces 13 101 13 [3,1,0,6,12,8,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step343224 : Forces 13 101 13 [3,1,0,6,0,8,12,9,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247010 : Forces 13 101 12 [3,1,0,6,0,8,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step343221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343222⟩, True.intro⟩, step343223⟩, True.intro⟩, step343224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161939 : Forces 13 101 11 [3,1,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step247006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247007⟩, True.intro⟩, step247008⟩, True.intro⟩, step247009⟩, True.intro⟩, step247010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96868 : Forces 13 101 10 [3,1,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step161934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161935⟩, True.intro⟩, step161936⟩, True.intro⟩, step161937⟩, True.intro⟩, step161938⟩, step161939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161940 : Forces 13 101 11 [3,1,0,6,0,8,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161941 : Forces 13 101 11 [3,1,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step247011 : Forces 13 101 12 [3,1,0,6,10,8,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247012 : Forces 13 101 12 [3,1,11,6,10,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step343225 : Forces 13 101 13 [3,1,0,6,10,8,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343226 : Forces 13 101 13 [3,1,12,6,10,8,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step401122 : Forces 13 101 14 [3,1,0,6,10,8,11,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401123 : Forces 13 101 14 [3,1,13,6,10,8,11,12,9,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step401124 : Forces 13 101 14 [3,1,0,6,10,8,11,12,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step343227 : Forces 13 101 13 [3,1,0,6,10,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343228 : Forces 13 101 13 [3,1,0,6,10,8,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247013 : Forces 13 101 12 [3,1,0,6,10,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343227⟩, True.intro⟩, step343228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343229 : Forces 13 101 13 [3,1,0,6,10,8,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343230 : Forces 13 101 13 [3,1,12,6,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step343231 : Forces 13 101 13 [3,1,0,6,10,8,12,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step401125 : Forces 13 101 14 [3,1,0,6,10,8,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401126 : Forces 13 101 14 [3,1,13,6,10,8,0,11,9,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step401127 : Forces 13 101 14 [3,1,0,6,10,8,13,11,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step343232 : Forces 13 101 13 [3,1,0,6,10,8,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step401125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247014 : Forces 13 101 12 [3,1,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343231⟩, True.intro⟩, True.intro⟩, step343232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247015 : Forces 13 101 12 [3,1,0,6,10,8,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step161942 : Forces 13 101 11 [3,1,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247013⟩, step247014⟩, True.intro⟩, step247015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247016 : Forces 13 101 12 [3,1,0,6,0,8,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step247017 : Forces 13 101 12 [3,1,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step343233 : Forces 13 101 13 [3,1,0,6,11,8,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343234 : Forces 13 101 13 [3,1,12,6,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step401128 : Forces 13 101 14 [3,1,0,6,11,8,10,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401129 : Forces 13 101 14 [3,1,13,6,11,8,10,12,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step401130 : Forces 13 101 14 [3,1,0,6,11,8,10,12,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step343235 : Forces 13 101 13 [3,1,0,6,11,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343236 : Forces 13 101 13 [3,1,0,6,11,8,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step247018 : Forces 13 101 12 [3,1,0,6,11,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step343233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343235⟩, True.intro⟩, step343236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343237 : Forces 13 101 13 [3,1,0,6,0,8,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343238 : Forces 13 101 13 [3,1,12,6,0,8,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step343239 : Forces 13 101 13 [3,1,0,6,12,8,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step343240 : Forces 13 101 13 [3,1,0,6,0,8,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247019 : Forces 13 101 12 [3,1,0,6,0,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step343237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343238⟩, True.intro⟩, step343239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247020 : Forces 13 101 12 [3,1,0,6,0,8,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step161943 : Forces 13 101 11 [3,1,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247017⟩, True.intro⟩, step247018⟩, True.intro⟩, True.intro⟩, step247019⟩, True.intro⟩, step247020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247021 : Forces 13 101 12 [3,1,0,6,0,8,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247022 : Forces 13 101 12 [3,1,11,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step247023 : Forces 13 101 12 [3,1,0,6,11,8,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step247024 : Forces 13 101 12 [3,1,0,6,0,8,11,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step343241 : Forces 13 101 13 [3,1,0,6,0,8,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343242 : Forces 13 101 13 [3,1,12,6,0,8,0,10,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343243 : Forces 13 101 13 [3,1,0,6,12,8,0,10,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step343244 : Forces 13 101 13 [3,1,0,6,0,8,12,10,9,11,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247025 : Forces 13 101 12 [3,1,0,6,0,8,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step343241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343242⟩, True.intro⟩, step343243⟩, True.intro⟩, step343244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161944 : Forces 13 101 11 [3,1,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step247021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247022⟩, True.intro⟩, step247023⟩, True.intro⟩, step247024⟩, True.intro⟩, True.intro⟩, step247025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247026 : Forces 13 101 12 [3,1,0,6,0,8,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247027 : Forces 13 101 12 [3,1,11,6,0,8,0,0,9,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step247028 : Forces 13 101 12 [3,1,0,6,11,8,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step247029 : Forces 13 101 12 [3,1,0,6,0,8,11,0,9,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step343245 : Forces 13 101 13 [3,1,0,6,0,8,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343246 : Forces 13 101 13 [3,1,12,6,0,8,0,11,9,10,5,2] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step343247 : Forces 13 101 13 [3,1,0,6,12,8,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step343248 : Forces 13 101 13 [3,1,0,6,0,8,12,11,9,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step247030 : Forces 13 101 12 [3,1,0,6,0,8,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step343245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343246⟩, True.intro⟩, step343247⟩, True.intro⟩, step343248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161945 : Forces 13 101 11 [3,1,0,6,0,8,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step247026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247027⟩, True.intro⟩, step247028⟩, True.intro⟩, step247029⟩, step247030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96869 : Forces 13 101 10 [3,1,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step161940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161941⟩, True.intro⟩, step161942⟩, True.intro⟩, step161943⟩, step161944⟩, True.intro⟩, step161945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161946 : Forces 13 101 11 [3,1,0,6,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161947 : Forces 13 101 11 [3,1,10,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step161948 : Forces 13 101 11 [3,1,0,6,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step247031 : Forces 13 101 12 [3,1,0,6,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step247032 : Forces 13 101 12 [3,1,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step343249 : Forces 13 101 13 [3,1,0,6,11,8,10,0,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343250 : Forces 13 101 13 [3,1,12,6,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401131 : Forces 13 101 14 [3,1,0,6,11,8,10,12,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401132 : Forces 13 101 14 [3,1,13,6,11,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401133 : Forces 13 101 14 [3,1,0,6,11,8,10,12,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step343251 : Forces 13 101 13 [3,1,0,6,11,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step401131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401134 : Forces 13 101 14 [3,1,0,6,11,8,10,0,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401135 : Forces 13 101 14 [3,1,13,6,11,8,10,0,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401136 : Forces 13 101 14 [3,1,0,6,11,8,10,13,12,9,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step343252 : Forces 13 101 13 [3,1,0,6,11,8,10,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step401134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247033 : Forces 13 101 12 [3,1,0,6,11,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step343249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343251⟩, step343252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343253 : Forces 13 101 13 [3,1,0,6,0,8,10,11,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343254 : Forces 13 101 13 [3,1,12,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343255 : Forces 13 101 13 [3,1,0,6,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step343256 : Forces 13 101 13 [3,1,0,6,0,8,10,11,12,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247034 : Forces 13 101 12 [3,1,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step343253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343254⟩, True.intro⟩, step343255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343257 : Forces 13 101 13 [3,1,0,6,0,8,10,0,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343258 : Forces 13 101 13 [3,1,12,6,0,8,10,0,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343259 : Forces 13 101 13 [3,1,0,6,12,8,10,0,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step401137 : Forces 13 101 14 [3,1,0,6,0,8,10,12,11,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401138 : Forces 13 101 14 [3,1,13,6,0,8,10,12,11,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401139 : Forces 13 101 14 [3,1,0,6,13,8,10,12,11,9,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step343260 : Forces 13 101 13 [3,1,0,6,0,8,10,12,11,9,5,2] [] Required := by
  refine splitGap ?_ step401137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401138⟩, True.intro⟩, step401139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247035 : Forces 13 101 12 [3,1,0,6,0,8,10,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step343257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343258⟩, True.intro⟩, step343259⟩, True.intro⟩, True.intro⟩, step343260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161949 : Forces 13 101 11 [3,1,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step247031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247032⟩, True.intro⟩, step247033⟩, True.intro⟩, True.intro⟩, step247034⟩, step247035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247036 : Forces 13 101 12 [3,1,0,6,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247037 : Forces 13 101 12 [3,1,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step343261 : Forces 13 101 13 [3,1,0,6,11,8,0,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343262 : Forces 13 101 13 [3,1,12,6,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401140 : Forces 13 101 14 [3,1,0,6,11,8,12,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401141 : Forces 13 101 14 [3,1,13,6,11,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401142 : Forces 13 101 14 [3,1,0,6,11,8,12,10,13,9,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step343263 : Forces 13 101 13 [3,1,0,6,11,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step401140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401143 : Forces 13 101 14 [3,1,0,6,11,8,0,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401144 : Forces 13 101 14 [3,1,13,6,11,8,0,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401145 : Forces 13 101 14 [3,1,0,6,11,8,13,10,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step343264 : Forces 13 101 13 [3,1,0,6,11,8,0,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step401143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247038 : Forces 13 101 12 [3,1,0,6,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step343261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343263⟩, True.intro⟩, step343264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343265 : Forces 13 101 13 [3,1,0,6,0,8,11,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343266 : Forces 13 101 13 [3,1,12,6,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401146 : Forces 13 101 14 [3,1,0,6,12,8,11,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401147 : Forces 13 101 14 [3,1,13,6,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401148 : Forces 13 101 14 [3,1,0,6,12,8,11,10,13,9,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step343267 : Forces 13 101 13 [3,1,0,6,12,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step401146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343268 : Forces 13 101 13 [3,1,0,6,0,8,11,10,12,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247039 : Forces 13 101 12 [3,1,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step343265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343266⟩, True.intro⟩, step343267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343269 : Forces 13 101 13 [3,1,0,6,0,8,0,10,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343270 : Forces 13 101 13 [3,1,12,6,0,8,0,10,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343271 : Forces 13 101 13 [3,1,0,6,12,8,0,10,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step343272 : Forces 13 101 13 [3,1,0,6,0,8,12,10,11,9,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247040 : Forces 13 101 12 [3,1,0,6,0,8,0,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step343269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343270⟩, True.intro⟩, step343271⟩, True.intro⟩, step343272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161950 : Forces 13 101 11 [3,1,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step247036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247037⟩, True.intro⟩, step247038⟩, True.intro⟩, step247039⟩, True.intro⟩, step247040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247041 : Forces 13 101 12 [3,1,0,6,0,8,0,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247042 : Forces 13 101 12 [3,1,11,6,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x3299273111ca40a51852882942),(1,p 0x4d320e61e3148),(1,p 0x4d11ce61a2948)] ?_
  decide +kernel

theorem step247043 : Forces 13 101 12 [3,1,0,6,11,8,0,0,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step247044 : Forces 13 101 12 [3,1,0,6,0,8,11,0,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step343273 : Forces 13 101 13 [3,1,0,6,0,8,0,11,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343274 : Forces 13 101 13 [3,1,12,6,0,8,0,11,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343275 : Forces 13 101 13 [3,1,0,6,12,8,0,11,10,9,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step401149 : Forces 13 101 14 [3,1,0,6,0,8,12,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401150 : Forces 13 101 14 [3,1,13,6,0,8,12,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401151 : Forces 13 101 14 [3,1,0,6,13,8,12,11,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step343276 : Forces 13 101 13 [3,1,0,6,0,8,12,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step401149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401150⟩, True.intro⟩, step401151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247045 : Forces 13 101 12 [3,1,0,6,0,8,0,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step343273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343274⟩, True.intro⟩, step343275⟩, True.intro⟩, step343276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161951 : Forces 13 101 11 [3,1,0,6,0,8,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step247041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247042⟩, True.intro⟩, step247043⟩, True.intro⟩, step247044⟩, step247045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96870 : Forces 13 101 10 [3,1,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step161946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161947⟩, True.intro⟩, step161948⟩, True.intro⟩, step161949⟩, step161950⟩, step161951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47194 : Forces 13 101 9 [3,1,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96865⟩, True.intro⟩, step96866⟩, True.intro⟩, step96867⟩, step96868⟩, step96869⟩, step96870⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
