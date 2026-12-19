import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14762 : Forces 13 101 8 [1,3,0,0,0,0,0,0,7,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step6840 : Forces 13 101 7 [1,3,0,0,0,0,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f2c518828c2),(1,p 0x196534d13cd24418820c2),(1,p 0x194d344f34b1c318818c2)] ?_
  decide +kernel

theorem step6841 : Forces 13 101 7 [1,3,6,0,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xca689e6962108),(6667,p 0x2689e6962108)] ?_
  decide +kernel

theorem step33632 : Forces 13 101 9 [1,3,0,6,0,0,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step33633 : Forces 13 101 9 [1,3,8,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step72460 : Forces 13 101 10 [1,3,0,6,8,0,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step72461 : Forces 13 101 10 [1,3,9,6,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step131332 : Forces 13 101 11 [1,3,0,6,8,9,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step131333 : Forces 13 101 11 [1,3,10,6,8,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step206028 : Forces 13 101 12 [1,3,0,6,8,9,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206029 : Forces 13 101 12 [1,3,11,6,8,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step297051 : Forces 13 101 13 [1,3,0,6,8,9,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297052 : Forces 13 101 13 [1,3,12,6,8,9,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step297053 : Forces 13 101 13 [1,3,0,6,8,9,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297054 : Forces 13 101 13 [1,3,0,6,8,9,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206030 : Forces 13 101 12 [1,3,0,6,8,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step297051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297053⟩, step297054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297055 : Forces 13 101 13 [1,3,0,6,8,9,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297056 : Forces 13 101 13 [1,3,12,6,8,9,10,0,11,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step297057 : Forces 13 101 13 [1,3,0,6,8,9,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297058 : Forces 13 101 13 [1,3,0,6,8,9,10,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206031 : Forces 13 101 12 [1,3,0,6,8,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297057⟩, True.intro⟩, step297058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297059 : Forces 13 101 13 [1,3,0,6,8,9,10,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297060 : Forces 13 101 13 [1,3,12,6,8,9,10,0,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step374143 : Forces 13 101 14 [1,3,0,6,8,9,10,12,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374144 : Forces 13 101 14 [1,3,13,6,8,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374145 : Forces 13 101 14 [1,3,0,6,8,9,10,12,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step297061 : Forces 13 101 13 [1,3,0,6,8,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step374143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297062 : Forces 13 101 13 [1,3,0,6,8,9,10,0,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206032 : Forces 13 101 12 [1,3,0,6,8,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step297059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297061⟩, step297062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131334 : Forces 13 101 11 [1,3,0,6,8,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206030⟩, step206031⟩, step206032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206033 : Forces 13 101 12 [1,3,0,6,8,9,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206034 : Forces 13 101 12 [1,3,11,6,8,9,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step297063 : Forces 13 101 13 [1,3,0,6,8,9,11,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297064 : Forces 13 101 13 [1,3,12,6,8,9,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step374146 : Forces 13 101 14 [1,3,0,6,8,9,11,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374147 : Forces 13 101 14 [1,3,13,6,8,9,11,10,12,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step374148 : Forces 13 101 14 [1,3,0,6,8,9,11,10,12,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step297065 : Forces 13 101 13 [1,3,0,6,8,9,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297066 : Forces 13 101 13 [1,3,0,6,8,9,11,10,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206035 : Forces 13 101 12 [1,3,0,6,8,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step297063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297065⟩, step297066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297067 : Forces 13 101 13 [1,3,0,6,8,9,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297068 : Forces 13 101 13 [1,3,12,6,8,9,0,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297069 : Forces 13 101 13 [1,3,0,6,8,9,12,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297070 : Forces 13 101 13 [1,3,0,6,8,9,0,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206036 : Forces 13 101 12 [1,3,0,6,8,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297069⟩, True.intro⟩, True.intro⟩, step297070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297071 : Forces 13 101 13 [1,3,0,6,8,9,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297072 : Forces 13 101 13 [1,3,12,6,8,9,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step374149 : Forces 13 101 14 [1,3,0,6,8,9,12,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374150 : Forces 13 101 14 [1,3,13,6,8,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374151 : Forces 13 101 14 [1,3,0,6,8,9,12,10,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step297073 : Forces 13 101 13 [1,3,0,6,8,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step374149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297074 : Forces 13 101 13 [1,3,0,6,8,9,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206037 : Forces 13 101 12 [1,3,0,6,8,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step297071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297073⟩, True.intro⟩, step297074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131335 : Forces 13 101 11 [1,3,0,6,8,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206035⟩, True.intro⟩, step206036⟩, step206037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206038 : Forces 13 101 12 [1,3,0,6,8,9,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206039 : Forces 13 101 12 [1,3,11,6,8,9,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step297075 : Forces 13 101 13 [1,3,0,6,8,9,11,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297076 : Forces 13 101 13 [1,3,12,6,8,9,11,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step297077 : Forces 13 101 13 [1,3,0,6,8,9,11,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step297078 : Forces 13 101 13 [1,3,0,6,8,9,11,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206040 : Forces 13 101 12 [1,3,0,6,8,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step297075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297077⟩, True.intro⟩, step297078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297079 : Forces 13 101 13 [1,3,0,6,8,9,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297080 : Forces 13 101 13 [1,3,12,6,8,9,0,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297081 : Forces 13 101 13 [1,3,0,6,8,9,12,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297082 : Forces 13 101 13 [1,3,0,6,8,9,0,11,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206041 : Forces 13 101 12 [1,3,0,6,8,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step297079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297081⟩, True.intro⟩, True.intro⟩, step297082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297083 : Forces 13 101 13 [1,3,0,6,8,9,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step297084 : Forces 13 101 13 [1,3,12,6,8,9,0,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297085 : Forces 13 101 13 [1,3,0,6,8,9,12,0,10,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step374152 : Forces 13 101 14 [1,3,0,6,8,9,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374153 : Forces 13 101 14 [1,3,13,6,8,9,0,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374154 : Forces 13 101 14 [1,3,0,6,8,9,13,12,10,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step297086 : Forces 13 101 13 [1,3,0,6,8,9,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206042 : Forces 13 101 12 [1,3,0,6,8,9,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step297083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297085⟩, step297086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131336 : Forces 13 101 11 [1,3,0,6,8,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206040⟩, step206041⟩, True.intro⟩, step206042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131337 : Forces 13 101 11 [1,3,0,6,8,9,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72462 : Forces 13 101 10 [1,3,0,6,8,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131334⟩, step131335⟩, step131336⟩, step131337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131338 : Forces 13 101 11 [1,3,0,6,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131339 : Forces 13 101 11 [1,3,10,6,8,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step206043 : Forces 13 101 12 [1,3,0,6,8,10,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206044 : Forces 13 101 12 [1,3,11,6,8,10,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297087 : Forces 13 101 13 [1,3,0,6,8,10,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297088 : Forces 13 101 13 [1,3,12,6,8,10,9,11,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step374155 : Forces 13 101 14 [1,3,0,6,8,10,9,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374156 : Forces 13 101 14 [1,3,13,6,8,10,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step374157 : Forces 13 101 14 [1,3,0,6,8,10,9,11,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step297089 : Forces 13 101 13 [1,3,0,6,8,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step374155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297090 : Forces 13 101 13 [1,3,0,6,8,10,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206045 : Forces 13 101 12 [1,3,0,6,8,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step297087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297089⟩, step297090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297091 : Forces 13 101 13 [1,3,0,6,8,10,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297092 : Forces 13 101 13 [1,3,12,6,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step374158 : Forces 13 101 14 [1,3,0,6,8,10,9,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374159 : Forces 13 101 14 [1,3,13,6,8,10,9,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step374160 : Forces 13 101 14 [1,3,0,6,8,10,9,12,11,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step297093 : Forces 13 101 13 [1,3,0,6,8,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step374158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297094 : Forces 13 101 13 [1,3,0,6,8,10,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206046 : Forces 13 101 12 [1,3,0,6,8,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297093⟩, True.intro⟩, step297094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206047 : Forces 13 101 12 [1,3,0,6,8,10,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131340 : Forces 13 101 11 [1,3,0,6,8,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206045⟩, step206046⟩, step206047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206048 : Forces 13 101 12 [1,3,0,6,8,0,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206049 : Forces 13 101 12 [1,3,11,6,8,0,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step206050 : Forces 13 101 12 [1,3,0,6,8,11,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step297095 : Forces 13 101 13 [1,3,0,6,8,0,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297096 : Forces 13 101 13 [1,3,12,6,8,0,9,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297097 : Forces 13 101 13 [1,3,0,6,8,12,9,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297098 : Forces 13 101 13 [1,3,0,6,8,0,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206051 : Forces 13 101 12 [1,3,0,6,8,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297096⟩, True.intro⟩, True.intro⟩, step297097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297099 : Forces 13 101 13 [1,3,0,6,8,0,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297100 : Forces 13 101 13 [1,3,12,6,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step374161 : Forces 13 101 14 [1,3,0,6,8,12,9,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374162 : Forces 13 101 14 [1,3,13,6,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374163 : Forces 13 101 14 [1,3,0,6,8,12,9,10,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step297101 : Forces 13 101 13 [1,3,0,6,8,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step374161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374164 : Forces 13 101 14 [1,3,0,6,8,0,9,10,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374165 : Forces 13 101 14 [1,3,13,6,8,0,9,10,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374166 : Forces 13 101 14 [1,3,0,6,8,13,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step297102 : Forces 13 101 13 [1,3,0,6,8,0,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step374164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374165⟩, True.intro⟩, True.intro⟩, step374166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206052 : Forces 13 101 12 [1,3,0,6,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step297099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297100⟩, True.intro⟩, True.intro⟩, step297101⟩, True.intro⟩, True.intro⟩, step297102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131341 : Forces 13 101 11 [1,3,0,6,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206049⟩, True.intro⟩, True.intro⟩, step206050⟩, True.intro⟩, True.intro⟩, step206051⟩, step206052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206053 : Forces 13 101 12 [1,3,0,6,8,0,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206054 : Forces 13 101 12 [1,3,11,6,8,0,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297103 : Forces 13 101 13 [1,3,0,6,8,11,9,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297104 : Forces 13 101 13 [1,3,12,6,8,11,9,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step374167 : Forces 13 101 14 [1,3,0,6,8,11,9,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374168 : Forces 13 101 14 [1,3,13,6,8,11,9,12,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step374169 : Forces 13 101 14 [1,3,0,6,8,11,9,12,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step297105 : Forces 13 101 13 [1,3,0,6,8,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step374167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297106 : Forces 13 101 13 [1,3,0,6,8,11,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step206055 : Forces 13 101 12 [1,3,0,6,8,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step297103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297105⟩, True.intro⟩, step297106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297107 : Forces 13 101 13 [1,3,0,6,8,0,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297108 : Forces 13 101 13 [1,3,12,6,8,0,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297109 : Forces 13 101 13 [1,3,0,6,8,12,9,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step374170 : Forces 13 101 14 [1,3,0,6,8,0,9,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374171 : Forces 13 101 14 [1,3,13,6,8,0,9,11,10,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step374172 : Forces 13 101 14 [1,3,0,6,8,13,9,11,10,12,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step297110 : Forces 13 101 13 [1,3,0,6,8,0,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step374170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374171⟩, True.intro⟩, True.intro⟩, step374172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206056 : Forces 13 101 12 [1,3,0,6,8,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step297107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297108⟩, True.intro⟩, True.intro⟩, step297109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297111 : Forces 13 101 13 [1,3,0,6,8,0,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297112 : Forces 13 101 13 [1,3,12,6,8,0,9,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297113 : Forces 13 101 13 [1,3,0,6,8,12,9,0,10,11,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step297114 : Forces 13 101 13 [1,3,0,6,8,0,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206057 : Forces 13 101 12 [1,3,0,6,8,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step297111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297112⟩, True.intro⟩, True.intro⟩, step297113⟩, True.intro⟩, step297114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131342 : Forces 13 101 11 [1,3,0,6,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206054⟩, True.intro⟩, True.intro⟩, step206055⟩, True.intro⟩, step206056⟩, True.intro⟩, step206057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206058 : Forces 13 101 12 [1,3,0,6,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206059 : Forces 13 101 12 [1,3,11,6,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step297115 : Forces 13 101 13 [1,3,0,6,8,11,9,0,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297116 : Forces 13 101 13 [1,3,12,6,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step374173 : Forces 13 101 14 [1,3,0,6,8,11,9,12,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374174 : Forces 13 101 14 [1,3,13,6,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374175 : Forces 13 101 14 [1,3,0,6,8,11,9,12,13,10,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step297117 : Forces 13 101 13 [1,3,0,6,8,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step374173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374176 : Forces 13 101 14 [1,3,0,6,8,11,9,0,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374177 : Forces 13 101 14 [1,3,13,6,8,11,9,0,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374178 : Forces 13 101 14 [1,3,0,6,8,11,9,13,12,10,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step297118 : Forces 13 101 13 [1,3,0,6,8,11,9,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step374176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206060 : Forces 13 101 12 [1,3,0,6,8,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step297115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297117⟩, step297118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297119 : Forces 13 101 13 [1,3,0,6,8,0,9,11,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297120 : Forces 13 101 13 [1,3,12,6,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297121 : Forces 13 101 13 [1,3,0,6,8,12,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step374179 : Forces 13 101 14 [1,3,0,6,8,0,9,11,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374180 : Forces 13 101 14 [1,3,13,6,8,0,9,11,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374181 : Forces 13 101 14 [1,3,0,6,8,13,9,11,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step297122 : Forces 13 101 13 [1,3,0,6,8,0,9,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step374179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374180⟩, True.intro⟩, True.intro⟩, step374181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206061 : Forces 13 101 12 [1,3,0,6,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step297119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297120⟩, True.intro⟩, True.intro⟩, step297121⟩, True.intro⟩, True.intro⟩, step297122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297123 : Forces 13 101 13 [1,3,0,6,8,0,9,0,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297124 : Forces 13 101 13 [1,3,12,6,8,0,9,0,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297125 : Forces 13 101 13 [1,3,0,6,8,12,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step297126 : Forces 13 101 13 [1,3,0,6,8,0,9,12,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206062 : Forces 13 101 12 [1,3,0,6,8,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step297123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297124⟩, True.intro⟩, True.intro⟩, step297125⟩, True.intro⟩, step297126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131343 : Forces 13 101 11 [1,3,0,6,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step206058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206059⟩, True.intro⟩, True.intro⟩, step206060⟩, True.intro⟩, step206061⟩, step206062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72463 : Forces 13 101 10 [1,3,0,6,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131339⟩, True.intro⟩, True.intro⟩, step131340⟩, True.intro⟩, step131341⟩, step131342⟩, step131343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131344 : Forces 13 101 11 [1,3,0,6,8,0,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step131345 : Forces 13 101 11 [1,3,10,6,8,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step206063 : Forces 13 101 12 [1,3,0,6,8,10,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206064 : Forces 13 101 12 [1,3,11,6,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297127 : Forces 13 101 13 [1,3,0,6,8,10,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297128 : Forces 13 101 13 [1,3,12,6,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step297129 : Forces 13 101 13 [1,3,0,6,8,10,11,9,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step374182 : Forces 13 101 14 [1,3,0,6,8,10,11,9,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374183 : Forces 13 101 14 [1,3,13,6,8,10,11,9,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step374184 : Forces 13 101 14 [1,3,0,6,8,10,11,9,13,12,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step297130 : Forces 13 101 13 [1,3,0,6,8,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step374182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206065 : Forces 13 101 12 [1,3,0,6,8,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step297127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297129⟩, step297130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297131 : Forces 13 101 13 [1,3,0,6,8,10,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297132 : Forces 13 101 13 [1,3,12,6,8,10,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step374185 : Forces 13 101 14 [1,3,0,6,8,10,12,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374186 : Forces 13 101 14 [1,3,13,6,8,10,12,9,11,0,5,2] [] Required := by
  refine collision 0 5 5 8 31 ?_
  decide +kernel

theorem step374187 : Forces 13 101 14 [1,3,0,6,8,10,12,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step297133 : Forces 13 101 13 [1,3,0,6,8,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step374185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374188 : Forces 13 101 14 [1,3,0,6,8,10,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374189 : Forces 13 101 14 [1,3,13,6,8,10,0,9,11,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step374190 : Forces 13 101 14 [1,3,0,6,8,10,13,9,11,12,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step297134 : Forces 13 101 13 [1,3,0,6,8,10,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step374188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206066 : Forces 13 101 12 [1,3,0,6,8,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step297131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297133⟩, True.intro⟩, True.intro⟩, step297134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206067 : Forces 13 101 12 [1,3,0,6,8,10,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131346 : Forces 13 101 11 [1,3,0,6,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206065⟩, True.intro⟩, step206066⟩, step206067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206068 : Forces 13 101 12 [1,3,0,6,8,0,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206069 : Forces 13 101 12 [1,3,11,6,8,0,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step206070 : Forces 13 101 12 [1,3,0,6,8,11,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step297135 : Forces 13 101 13 [1,3,0,6,8,0,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297136 : Forces 13 101 13 [1,3,12,6,8,0,10,9,11,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step297137 : Forces 13 101 13 [1,3,0,6,8,12,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step297138 : Forces 13 101 13 [1,3,0,6,8,0,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206071 : Forces 13 101 12 [1,3,0,6,8,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step297135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297136⟩, True.intro⟩, True.intro⟩, step297137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297139 : Forces 13 101 13 [1,3,0,6,8,0,10,9,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297140 : Forces 13 101 13 [1,3,12,6,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step374191 : Forces 13 101 14 [1,3,0,6,8,12,10,9,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374192 : Forces 13 101 14 [1,3,13,6,8,12,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374193 : Forces 13 101 14 [1,3,0,6,8,12,10,9,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step297141 : Forces 13 101 13 [1,3,0,6,8,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step374191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374194 : Forces 13 101 14 [1,3,0,6,8,0,10,9,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374195 : Forces 13 101 14 [1,3,13,6,8,0,10,9,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374196 : Forces 13 101 14 [1,3,0,6,8,13,10,9,12,11,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step297142 : Forces 13 101 13 [1,3,0,6,8,0,10,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step374194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374195⟩, True.intro⟩, True.intro⟩, step374196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206072 : Forces 13 101 12 [1,3,0,6,8,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step297139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297140⟩, True.intro⟩, True.intro⟩, step297141⟩, True.intro⟩, True.intro⟩, step297142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131347 : Forces 13 101 11 [1,3,0,6,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206069⟩, True.intro⟩, True.intro⟩, step206070⟩, True.intro⟩, True.intro⟩, step206071⟩, step206072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206073 : Forces 13 101 12 [1,3,0,6,8,0,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206074 : Forces 13 101 12 [1,3,11,6,8,0,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step206075 : Forces 13 101 12 [1,3,0,6,8,11,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step297143 : Forces 13 101 13 [1,3,0,6,8,0,11,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297144 : Forces 13 101 13 [1,3,12,6,8,0,11,9,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step297145 : Forces 13 101 13 [1,3,0,6,8,12,11,9,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step297146 : Forces 13 101 13 [1,3,0,6,8,0,11,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206076 : Forces 13 101 12 [1,3,0,6,8,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step297143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297144⟩, True.intro⟩, True.intro⟩, step297145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297147 : Forces 13 101 13 [1,3,0,6,8,0,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297148 : Forces 13 101 13 [1,3,12,6,8,0,0,9,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297149 : Forces 13 101 13 [1,3,0,6,8,12,0,9,10,11,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step297150 : Forces 13 101 13 [1,3,0,6,8,0,12,9,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206077 : Forces 13 101 12 [1,3,0,6,8,0,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step297147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297148⟩, True.intro⟩, True.intro⟩, step297149⟩, step297150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131348 : Forces 13 101 11 [1,3,0,6,8,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step206073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206074⟩, True.intro⟩, True.intro⟩, step206075⟩, step206076⟩, True.intro⟩, True.intro⟩, step206077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206078 : Forces 13 101 12 [1,3,0,6,8,0,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step206079 : Forces 13 101 12 [1,3,11,6,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step297151 : Forces 13 101 13 [1,3,0,6,8,11,0,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297152 : Forces 13 101 13 [1,3,12,6,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step374197 : Forces 13 101 14 [1,3,0,6,8,11,12,9,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374198 : Forces 13 101 14 [1,3,13,6,8,11,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374199 : Forces 13 101 14 [1,3,0,6,8,11,12,9,13,10,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step297153 : Forces 13 101 13 [1,3,0,6,8,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step374197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374200 : Forces 13 101 14 [1,3,0,6,8,11,0,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374201 : Forces 13 101 14 [1,3,13,6,8,11,0,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374202 : Forces 13 101 14 [1,3,0,6,8,11,13,9,12,10,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step297154 : Forces 13 101 13 [1,3,0,6,8,11,0,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step374200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206080 : Forces 13 101 12 [1,3,0,6,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step297151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297153⟩, True.intro⟩, step297154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297155 : Forces 13 101 13 [1,3,0,6,8,0,11,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step297156 : Forces 13 101 13 [1,3,12,6,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297157 : Forces 13 101 13 [1,3,0,6,8,12,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step374203 : Forces 13 101 14 [1,3,0,6,8,0,11,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374204 : Forces 13 101 14 [1,3,13,6,8,0,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374205 : Forces 13 101 14 [1,3,0,6,8,13,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step297158 : Forces 13 101 13 [1,3,0,6,8,0,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step374203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374204⟩, True.intro⟩, True.intro⟩, step374205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206081 : Forces 13 101 12 [1,3,0,6,8,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step297155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297156⟩, True.intro⟩, True.intro⟩, step297157⟩, True.intro⟩, True.intro⟩, step297158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297159 : Forces 13 101 13 [1,3,0,6,8,0,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297160 : Forces 13 101 13 [1,3,12,6,8,0,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297161 : Forces 13 101 13 [1,3,0,6,8,12,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step297162 : Forces 13 101 13 [1,3,0,6,8,0,12,9,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206082 : Forces 13 101 12 [1,3,0,6,8,0,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step297159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297160⟩, True.intro⟩, True.intro⟩, step297161⟩, step297162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131349 : Forces 13 101 11 [1,3,0,6,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step206078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206079⟩, True.intro⟩, True.intro⟩, step206080⟩, step206081⟩, True.intro⟩, step206082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72464 : Forces 13 101 10 [1,3,0,6,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131345⟩, True.intro⟩, True.intro⟩, step131346⟩, step131347⟩, True.intro⟩, step131348⟩, step131349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131350 : Forces 13 101 11 [1,3,0,6,8,0,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step131351 : Forces 13 101 11 [1,3,10,6,8,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step206083 : Forces 13 101 12 [1,3,0,6,8,10,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206084 : Forces 13 101 12 [1,3,11,6,8,10,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297163 : Forces 13 101 13 [1,3,0,6,8,10,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297164 : Forces 13 101 13 [1,3,12,6,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step297165 : Forces 13 101 13 [1,3,0,6,8,10,11,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297166 : Forces 13 101 13 [1,3,0,6,8,10,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step206085 : Forces 13 101 12 [1,3,0,6,8,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297165⟩, True.intro⟩, step297166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297167 : Forces 13 101 13 [1,3,0,6,8,10,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297168 : Forces 13 101 13 [1,3,12,6,8,10,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step374206 : Forces 13 101 14 [1,3,0,6,8,10,12,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374207 : Forces 13 101 14 [1,3,13,6,8,10,12,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step374208 : Forces 13 101 14 [1,3,0,6,8,10,12,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step297169 : Forces 13 101 13 [1,3,0,6,8,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step374206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374209 : Forces 13 101 14 [1,3,0,6,8,10,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374210 : Forces 13 101 14 [1,3,13,6,8,10,0,11,9,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step374211 : Forces 13 101 14 [1,3,0,6,8,10,13,11,9,12,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step297170 : Forces 13 101 13 [1,3,0,6,8,10,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step374209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206086 : Forces 13 101 12 [1,3,0,6,8,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step297167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297169⟩, True.intro⟩, True.intro⟩, step297170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206087 : Forces 13 101 12 [1,3,0,6,8,10,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131352 : Forces 13 101 11 [1,3,0,6,8,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206085⟩, step206086⟩, True.intro⟩, step206087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206088 : Forces 13 101 12 [1,3,0,6,8,0,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206089 : Forces 13 101 12 [1,3,11,6,8,0,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step297171 : Forces 13 101 13 [1,3,0,6,8,11,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297172 : Forces 13 101 13 [1,3,12,6,8,11,10,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step297173 : Forces 13 101 13 [1,3,0,6,8,11,10,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step297174 : Forces 13 101 13 [1,3,0,6,8,11,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step206090 : Forces 13 101 12 [1,3,0,6,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297173⟩, True.intro⟩, step297174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297175 : Forces 13 101 13 [1,3,0,6,8,0,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297176 : Forces 13 101 13 [1,3,12,6,8,0,10,11,9,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step297177 : Forces 13 101 13 [1,3,0,6,8,12,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step297178 : Forces 13 101 13 [1,3,0,6,8,0,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206091 : Forces 13 101 12 [1,3,0,6,8,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step297175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297176⟩, True.intro⟩, True.intro⟩, step297177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297179 : Forces 13 101 13 [1,3,0,6,8,0,10,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297180 : Forces 13 101 13 [1,3,12,6,8,0,10,0,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297181 : Forces 13 101 13 [1,3,0,6,8,12,10,0,9,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step374212 : Forces 13 101 14 [1,3,0,6,8,0,10,12,9,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374213 : Forces 13 101 14 [1,3,13,6,8,0,10,12,9,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374214 : Forces 13 101 14 [1,3,0,6,8,13,10,12,9,11,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step297182 : Forces 13 101 13 [1,3,0,6,8,0,10,12,9,11,5,2] [] Required := by
  refine splitGap ?_ step374212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374213⟩, True.intro⟩, True.intro⟩, step374214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206092 : Forces 13 101 12 [1,3,0,6,8,0,10,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step297179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297180⟩, True.intro⟩, True.intro⟩, step297181⟩, True.intro⟩, step297182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131353 : Forces 13 101 11 [1,3,0,6,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206089⟩, True.intro⟩, True.intro⟩, step206090⟩, True.intro⟩, step206091⟩, True.intro⟩, step206092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206093 : Forces 13 101 12 [1,3,0,6,8,0,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206094 : Forces 13 101 12 [1,3,11,6,8,0,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step206095 : Forces 13 101 12 [1,3,0,6,8,11,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step297183 : Forces 13 101 13 [1,3,0,6,8,0,11,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step297184 : Forces 13 101 13 [1,3,12,6,8,0,11,10,9,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step374215 : Forces 13 101 14 [1,3,0,6,8,12,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374216 : Forces 13 101 14 [1,3,13,6,8,12,11,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step374217 : Forces 13 101 14 [1,3,0,6,8,12,11,10,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step297185 : Forces 13 101 13 [1,3,0,6,8,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297186 : Forces 13 101 13 [1,3,0,6,8,0,11,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206096 : Forces 13 101 12 [1,3,0,6,8,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step297183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297184⟩, True.intro⟩, True.intro⟩, step297185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297187 : Forces 13 101 13 [1,3,0,6,8,0,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297188 : Forces 13 101 13 [1,3,12,6,8,0,0,10,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297189 : Forces 13 101 13 [1,3,0,6,8,12,0,10,9,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step374218 : Forces 13 101 14 [1,3,0,6,8,0,12,10,9,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374219 : Forces 13 101 14 [1,3,13,6,8,0,12,10,9,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374220 : Forces 13 101 14 [1,3,0,6,8,13,12,10,9,11,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step297190 : Forces 13 101 13 [1,3,0,6,8,0,12,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step374218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374219⟩, True.intro⟩, True.intro⟩, step374220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206097 : Forces 13 101 12 [1,3,0,6,8,0,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step297187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297188⟩, True.intro⟩, True.intro⟩, step297189⟩, step297190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131354 : Forces 13 101 11 [1,3,0,6,8,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step206093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206094⟩, True.intro⟩, True.intro⟩, step206095⟩, step206096⟩, True.intro⟩, True.intro⟩, step206097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206098 : Forces 13 101 12 [1,3,0,6,8,0,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step206099 : Forces 13 101 12 [1,3,11,6,8,0,0,0,9,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step206100 : Forces 13 101 12 [1,3,0,6,8,11,0,0,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step297191 : Forces 13 101 13 [1,3,0,6,8,0,11,0,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step297192 : Forces 13 101 13 [1,3,12,6,8,0,11,0,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297193 : Forces 13 101 13 [1,3,0,6,8,12,11,0,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step374221 : Forces 13 101 14 [1,3,0,6,8,0,11,12,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374222 : Forces 13 101 14 [1,3,13,6,8,0,11,12,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374223 : Forces 13 101 14 [1,3,0,6,8,13,11,12,9,10,5,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step297194 : Forces 13 101 13 [1,3,0,6,8,0,11,12,9,10,5,2] [] Required := by
  refine splitGap ?_ step374221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374222⟩, True.intro⟩, True.intro⟩, step374223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206101 : Forces 13 101 12 [1,3,0,6,8,0,11,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step297191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297192⟩, True.intro⟩, True.intro⟩, step297193⟩, True.intro⟩, step297194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297195 : Forces 13 101 13 [1,3,0,6,8,0,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step297196 : Forces 13 101 13 [1,3,12,6,8,0,0,11,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297197 : Forces 13 101 13 [1,3,0,6,8,12,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step374224 : Forces 13 101 14 [1,3,0,6,8,0,12,11,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374225 : Forces 13 101 14 [1,3,13,6,8,0,12,11,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446206 : Forces 13 101 17 [1,3,0,6,8,13,12,11,9,10,5,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step446207 : Forces 13 101 17 [1,3,16,6,8,13,12,11,9,10,5,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step437599 : Forces 13 101 16 [1,3,0,6,8,13,12,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step446206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416718 : Forces 13 101 15 [1,3,0,6,8,13,12,11,9,10,5,2] [] Required := by
  refine advance 9 11 ?_ step437599
  decide +kernel

theorem step374226 : Forces 13 101 14 [1,3,0,6,8,13,12,11,9,10,5,2] [] Required := by
  refine advance 3 5 ?_ step416718
  decide +kernel

theorem step297198 : Forces 13 101 13 [1,3,0,6,8,0,12,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step374224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374225⟩, True.intro⟩, True.intro⟩, step374226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206102 : Forces 13 101 12 [1,3,0,6,8,0,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step297195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297196⟩, True.intro⟩, True.intro⟩, step297197⟩, step297198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131355 : Forces 13 101 11 [1,3,0,6,8,0,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step206098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206099⟩, True.intro⟩, True.intro⟩, step206100⟩, step206101⟩, step206102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72465 : Forces 13 101 10 [1,3,0,6,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131351⟩, True.intro⟩, True.intro⟩, step131352⟩, step131353⟩, step131354⟩, True.intro⟩, step131355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72466 : Forces 13 101 10 [1,3,0,6,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33634 : Forces 13 101 9 [1,3,0,6,8,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72461⟩, True.intro⟩, True.intro⟩, step72462⟩, step72463⟩, step72464⟩, step72465⟩, step72466⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
