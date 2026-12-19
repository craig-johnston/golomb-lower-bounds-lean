import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72698 : Forces 13 101 10 [1,3,0,0,0,0,0,8,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step72699 : Forces 13 101 10 [1,3,9,0,0,0,0,8,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step132298 : Forces 13 101 11 [1,3,0,9,0,0,0,8,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step132299 : Forces 13 101 11 [1,3,10,9,0,0,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step208783 : Forces 13 101 12 [1,3,0,9,10,0,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208784 : Forces 13 101 12 [1,3,11,9,10,0,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301260 : Forces 13 101 13 [1,3,0,9,10,11,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301261 : Forces 13 101 13 [1,3,12,9,10,11,0,8,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step375898 : Forces 13 101 14 [1,3,0,9,10,11,12,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375899 : Forces 13 101 14 [1,3,13,9,10,11,12,8,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step375900 : Forces 13 101 14 [1,3,0,9,10,11,12,8,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step301262 : Forces 13 101 13 [1,3,0,9,10,11,12,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301263 : Forces 13 101 13 [1,3,0,9,10,11,0,8,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208785 : Forces 13 101 12 [1,3,0,9,10,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301262⟩, True.intro⟩, True.intro⟩, step301263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208786 : Forces 13 101 12 [1,3,0,9,10,0,11,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step208787 : Forces 13 101 12 [1,3,0,9,10,0,0,8,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step132300 : Forces 13 101 11 [1,3,0,9,10,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208784⟩, True.intro⟩, True.intro⟩, step208785⟩, step208786⟩, True.intro⟩, True.intro⟩, step208787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208788 : Forces 13 101 12 [1,3,0,9,0,10,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208789 : Forces 13 101 12 [1,3,11,9,0,10,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301264 : Forces 13 101 13 [1,3,0,9,11,10,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301265 : Forces 13 101 13 [1,3,12,9,11,10,0,8,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step301266 : Forces 13 101 13 [1,3,0,9,11,10,12,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step301267 : Forces 13 101 13 [1,3,0,9,11,10,0,8,6,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step208790 : Forces 13 101 12 [1,3,0,9,11,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301266⟩, True.intro⟩, True.intro⟩, step301267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301268 : Forces 13 101 13 [1,3,0,9,0,10,11,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301269 : Forces 13 101 13 [1,3,12,9,0,10,11,8,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step301270 : Forces 13 101 13 [1,3,0,9,12,10,11,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step301271 : Forces 13 101 13 [1,3,0,9,0,10,11,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208791 : Forces 13 101 12 [1,3,0,9,0,10,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301269⟩, True.intro⟩, step301270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208792 : Forces 13 101 12 [1,3,0,9,0,10,0,8,6,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step132301 : Forces 13 101 11 [1,3,0,9,0,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208789⟩, True.intro⟩, step208790⟩, True.intro⟩, step208791⟩, True.intro⟩, True.intro⟩, step208792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208793 : Forces 13 101 12 [1,3,0,9,0,0,10,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208794 : Forces 13 101 12 [1,3,11,9,0,0,10,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301272 : Forces 13 101 13 [1,3,0,9,11,0,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step301273 : Forces 13 101 13 [1,3,12,9,11,0,10,8,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step375901 : Forces 13 101 14 [1,3,0,9,11,12,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375902 : Forces 13 101 14 [1,3,13,9,11,12,10,8,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375903 : Forces 13 101 14 [1,3,0,9,11,12,10,8,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step301274 : Forces 13 101 13 [1,3,0,9,11,12,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301275 : Forces 13 101 13 [1,3,0,9,11,0,10,8,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step208795 : Forces 13 101 12 [1,3,0,9,11,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301273⟩, True.intro⟩, True.intro⟩, step301274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301276 : Forces 13 101 13 [1,3,0,9,0,11,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301277 : Forces 13 101 13 [1,3,12,9,0,11,10,8,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step301278 : Forces 13 101 13 [1,3,0,9,12,11,10,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step301279 : Forces 13 101 13 [1,3,0,9,0,11,10,8,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step208796 : Forces 13 101 12 [1,3,0,9,0,11,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301277⟩, True.intro⟩, step301278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208797 : Forces 13 101 12 [1,3,0,9,0,0,10,8,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step132302 : Forces 13 101 11 [1,3,0,9,0,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208794⟩, True.intro⟩, step208795⟩, step208796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132303 : Forces 13 101 11 [1,3,0,9,0,0,0,8,6,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step72700 : Forces 13 101 10 [1,3,0,9,0,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step132298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132299⟩, True.intro⟩, step132300⟩, step132301⟩, step132302⟩, True.intro⟩, True.intro⟩, step132303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132304 : Forces 13 101 11 [1,3,0,0,9,0,0,8,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step132305 : Forces 13 101 11 [1,3,10,0,9,0,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step208798 : Forces 13 101 12 [1,3,0,10,9,0,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208799 : Forces 13 101 12 [1,3,11,10,9,0,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301280 : Forces 13 101 13 [1,3,0,10,9,11,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375904 : Forces 13 101 14 [1,3,12,10,9,11,0,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449767 : Forces 13 101 18 [1,3,12,10,9,11,13,8,6,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449768 : Forces 13 101 18 [1,3,12,10,9,11,13,8,6,17,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step446323 : Forces 13 101 17 [1,3,12,10,9,11,13,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step449767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437950 : Forces 13 101 16 [1,3,12,10,9,11,13,8,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step446323
  decide +kernel

theorem step417287 : Forces 13 101 15 [1,3,12,10,9,11,13,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step437950
  decide +kernel

theorem step375905 : Forces 13 101 14 [1,3,12,10,9,11,13,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417287
  decide +kernel

theorem step375906 : Forces 13 101 14 [1,3,12,10,9,11,0,8,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301281 : Forces 13 101 13 [1,3,12,10,9,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375905⟩, True.intro⟩, True.intro⟩, step375906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301282 : Forces 13 101 13 [1,3,0,10,9,11,12,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step301283 : Forces 13 101 13 [1,3,0,10,9,11,0,8,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208800 : Forces 13 101 12 [1,3,0,10,9,11,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301282⟩, True.intro⟩, True.intro⟩, step301283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208801 : Forces 13 101 12 [1,3,0,10,9,0,11,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step208802 : Forces 13 101 12 [1,3,0,10,9,0,0,8,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step132306 : Forces 13 101 11 [1,3,0,10,9,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208799⟩, True.intro⟩, True.intro⟩, step208800⟩, step208801⟩, True.intro⟩, True.intro⟩, step208802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208803 : Forces 13 101 12 [1,3,0,0,9,10,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step208804 : Forces 13 101 12 [1,3,11,0,9,10,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301284 : Forces 13 101 13 [1,3,0,11,9,10,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375907 : Forces 13 101 14 [1,3,12,11,9,10,0,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375908 : Forces 13 101 14 [1,3,12,11,9,10,13,8,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375909 : Forces 13 101 14 [1,3,12,11,9,10,0,8,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step301285 : Forces 13 101 13 [1,3,12,11,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375908⟩, True.intro⟩, True.intro⟩, step375909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301286 : Forces 13 101 13 [1,3,0,11,9,10,12,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step301287 : Forces 13 101 13 [1,3,0,11,9,10,0,8,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208805 : Forces 13 101 12 [1,3,0,11,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301286⟩, True.intro⟩, True.intro⟩, step301287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208806 : Forces 13 101 12 [1,3,0,0,9,10,11,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step208807 : Forces 13 101 12 [1,3,0,0,9,10,0,8,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step132307 : Forces 13 101 11 [1,3,0,0,9,10,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208804⟩, step208805⟩, True.intro⟩, True.intro⟩, step208806⟩, True.intro⟩, True.intro⟩, step208807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208808 : Forces 13 101 12 [1,3,0,0,9,0,10,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208809 : Forces 13 101 12 [1,3,11,0,9,0,10,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301288 : Forces 13 101 13 [1,3,0,11,9,0,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step375910 : Forces 13 101 14 [1,3,12,11,9,0,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step375911 : Forces 13 101 14 [1,3,12,11,9,13,10,8,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step375912 : Forces 13 101 14 [1,3,12,11,9,0,10,8,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step301289 : Forces 13 101 13 [1,3,12,11,9,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375913 : Forces 13 101 14 [1,3,0,11,9,12,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375914 : Forces 13 101 14 [1,3,13,11,9,12,10,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step375915 : Forces 13 101 14 [1,3,0,11,9,12,10,8,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step301290 : Forces 13 101 13 [1,3,0,11,9,12,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301291 : Forces 13 101 13 [1,3,0,11,9,0,10,8,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step208810 : Forces 13 101 12 [1,3,0,11,9,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301289⟩, True.intro⟩, True.intro⟩, step301290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301292 : Forces 13 101 13 [1,3,0,0,9,11,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375916 : Forces 13 101 14 [1,3,12,0,9,11,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375917 : Forces 13 101 14 [1,3,12,13,9,11,10,8,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step375918 : Forces 13 101 14 [1,3,12,0,9,11,10,8,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301293 : Forces 13 101 13 [1,3,12,0,9,11,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301294 : Forces 13 101 13 [1,3,0,12,9,11,10,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step301295 : Forces 13 101 13 [1,3,0,0,9,11,10,8,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step208811 : Forces 13 101 12 [1,3,0,0,9,11,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301293⟩, step301294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208812 : Forces 13 101 12 [1,3,0,0,9,0,10,8,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step132308 : Forces 13 101 11 [1,3,0,0,9,0,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208809⟩, step208810⟩, True.intro⟩, step208811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132309 : Forces 13 101 11 [1,3,0,0,9,0,0,8,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step72701 : Forces 13 101 10 [1,3,0,0,9,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step132304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132305⟩, step132306⟩, True.intro⟩, step132307⟩, step132308⟩, True.intro⟩, True.intro⟩, step132309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132310 : Forces 13 101 11 [1,3,0,0,0,9,0,8,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step132311 : Forces 13 101 11 [1,3,10,0,0,9,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step208813 : Forces 13 101 12 [1,3,0,10,0,9,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208814 : Forces 13 101 12 [1,3,11,10,0,9,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301296 : Forces 13 101 13 [1,3,0,10,11,9,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375919 : Forces 13 101 14 [1,3,12,10,11,9,0,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375920 : Forces 13 101 14 [1,3,12,10,11,9,13,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step375921 : Forces 13 101 14 [1,3,12,10,11,9,0,8,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301297 : Forces 13 101 13 [1,3,12,10,11,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375920⟩, True.intro⟩, True.intro⟩, step375921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301298 : Forces 13 101 13 [1,3,0,10,11,9,12,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step301299 : Forces 13 101 13 [1,3,0,10,11,9,0,8,6,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step208815 : Forces 13 101 12 [1,3,0,10,11,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301298⟩, True.intro⟩, True.intro⟩, step301299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301300 : Forces 13 101 13 [1,3,0,10,0,9,11,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301301 : Forces 13 101 13 [1,3,12,10,0,9,11,8,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step375922 : Forces 13 101 14 [1,3,0,10,12,9,11,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437951 : Forces 13 101 16 [1,3,13,10,12,9,11,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step437952 : Forces 13 101 16 [1,3,13,10,12,9,11,8,6,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step417288 : Forces 13 101 15 [1,3,13,10,12,9,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step437951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375923 : Forces 13 101 14 [1,3,13,10,12,9,11,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417288
  decide +kernel

theorem step375924 : Forces 13 101 14 [1,3,0,10,12,9,11,8,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step301302 : Forces 13 101 13 [1,3,0,10,12,9,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301303 : Forces 13 101 13 [1,3,0,10,0,9,11,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208816 : Forces 13 101 12 [1,3,0,10,0,9,11,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301301⟩, True.intro⟩, step301302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208817 : Forces 13 101 12 [1,3,0,10,0,9,0,8,6,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step132312 : Forces 13 101 11 [1,3,0,10,0,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208814⟩, True.intro⟩, step208815⟩, True.intro⟩, step208816⟩, True.intro⟩, True.intro⟩, step208817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208818 : Forces 13 101 12 [1,3,0,0,10,9,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step208819 : Forces 13 101 12 [1,3,11,0,10,9,0,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301304 : Forces 13 101 13 [1,3,0,11,10,9,0,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375925 : Forces 13 101 14 [1,3,12,11,10,9,0,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375926 : Forces 13 101 14 [1,3,12,11,10,9,13,8,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375927 : Forces 13 101 14 [1,3,12,11,10,9,0,8,6,13,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step301305 : Forces 13 101 13 [1,3,12,11,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375926⟩, True.intro⟩, True.intro⟩, step375927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301306 : Forces 13 101 13 [1,3,0,11,10,9,12,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step301307 : Forces 13 101 13 [1,3,0,11,10,9,0,8,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208820 : Forces 13 101 12 [1,3,0,11,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301306⟩, True.intro⟩, True.intro⟩, step301307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208821 : Forces 13 101 12 [1,3,0,0,10,9,11,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step208822 : Forces 13 101 12 [1,3,0,0,10,9,0,8,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step132313 : Forces 13 101 11 [1,3,0,0,10,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208819⟩, step208820⟩, True.intro⟩, True.intro⟩, step208821⟩, True.intro⟩, True.intro⟩, step208822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208823 : Forces 13 101 12 [1,3,0,0,0,9,10,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208824 : Forces 13 101 12 [1,3,11,0,0,9,10,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301308 : Forces 13 101 13 [1,3,0,11,0,9,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301309 : Forces 13 101 13 [1,3,12,11,0,9,10,8,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step375928 : Forces 13 101 14 [1,3,0,11,12,9,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375929 : Forces 13 101 14 [1,3,13,11,12,9,10,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step375930 : Forces 13 101 14 [1,3,0,11,12,9,10,8,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step301310 : Forces 13 101 13 [1,3,0,11,12,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301311 : Forces 13 101 13 [1,3,0,11,0,9,10,8,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208825 : Forces 13 101 12 [1,3,0,11,0,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301309⟩, True.intro⟩, step301310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301312 : Forces 13 101 13 [1,3,0,0,11,9,10,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375931 : Forces 13 101 14 [1,3,12,0,11,9,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375932 : Forces 13 101 14 [1,3,12,13,11,9,10,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step375933 : Forces 13 101 14 [1,3,12,0,11,9,10,8,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301313 : Forces 13 101 13 [1,3,12,0,11,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375934 : Forces 13 101 14 [1,3,0,12,11,9,10,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437953 : Forces 13 101 16 [1,3,13,12,11,9,10,8,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step437954 : Forces 13 101 16 [1,3,13,12,11,9,10,8,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step417289 : Forces 13 101 15 [1,3,13,12,11,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step437953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375935 : Forces 13 101 14 [1,3,13,12,11,9,10,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417289
  decide +kernel

theorem step375936 : Forces 13 101 14 [1,3,0,12,11,9,10,8,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301314 : Forces 13 101 13 [1,3,0,12,11,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301315 : Forces 13 101 13 [1,3,0,0,11,9,10,8,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208826 : Forces 13 101 12 [1,3,0,0,11,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301313⟩, step301314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208827 : Forces 13 101 12 [1,3,0,0,0,9,10,8,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step132314 : Forces 13 101 11 [1,3,0,0,0,9,10,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208824⟩, step208825⟩, step208826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132315 : Forces 13 101 11 [1,3,0,0,0,9,0,8,6,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step72702 : Forces 13 101 10 [1,3,0,0,0,9,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step132310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132311⟩, step132312⟩, step132313⟩, True.intro⟩, step132314⟩, True.intro⟩, True.intro⟩, step132315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132316 : Forces 13 101 11 [1,3,0,0,0,0,9,8,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step132317 : Forces 13 101 11 [1,3,10,0,0,0,9,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step208828 : Forces 13 101 12 [1,3,0,10,0,0,9,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208829 : Forces 13 101 12 [1,3,11,10,0,0,9,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301316 : Forces 13 101 13 [1,3,0,10,11,0,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step375937 : Forces 13 101 14 [1,3,12,10,11,0,9,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step375938 : Forces 13 101 14 [1,3,12,10,11,13,9,8,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375939 : Forces 13 101 14 [1,3,12,10,11,0,9,8,6,13,5,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step301317 : Forces 13 101 13 [1,3,12,10,11,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301318 : Forces 13 101 13 [1,3,0,10,11,12,9,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step301319 : Forces 13 101 13 [1,3,0,10,11,0,9,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208830 : Forces 13 101 12 [1,3,0,10,11,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301317⟩, True.intro⟩, True.intro⟩, step301318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301320 : Forces 13 101 13 [1,3,0,10,0,11,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step375940 : Forces 13 101 14 [1,3,12,10,0,11,9,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step375941 : Forces 13 101 14 [1,3,12,10,13,11,9,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step375942 : Forces 13 101 14 [1,3,12,10,0,11,9,8,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step301321 : Forces 13 101 13 [1,3,12,10,0,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301322 : Forces 13 101 13 [1,3,0,10,12,11,9,8,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step301323 : Forces 13 101 13 [1,3,0,10,0,11,9,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208831 : Forces 13 101 12 [1,3,0,10,0,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301321⟩, True.intro⟩, step301322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208832 : Forces 13 101 12 [1,3,0,10,0,0,9,8,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step132318 : Forces 13 101 11 [1,3,0,10,0,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208829⟩, True.intro⟩, step208830⟩, step208831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208833 : Forces 13 101 12 [1,3,0,0,10,0,9,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208834 : Forces 13 101 12 [1,3,11,0,10,0,9,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301324 : Forces 13 101 13 [1,3,0,11,10,0,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step301325 : Forces 13 101 13 [1,3,12,11,10,0,9,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step301326 : Forces 13 101 13 [1,3,0,11,10,12,9,8,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step301327 : Forces 13 101 13 [1,3,0,11,10,0,9,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208835 : Forces 13 101 12 [1,3,0,11,10,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301325⟩, True.intro⟩, True.intro⟩, step301326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301328 : Forces 13 101 13 [1,3,0,0,10,11,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375943 : Forces 13 101 14 [1,3,12,0,10,11,9,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375944 : Forces 13 101 14 [1,3,12,13,10,11,9,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step375945 : Forces 13 101 14 [1,3,12,0,10,11,9,8,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step301329 : Forces 13 101 13 [1,3,12,0,10,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375946 : Forces 13 101 14 [1,3,0,12,10,11,9,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375947 : Forces 13 101 14 [1,3,13,12,10,11,9,8,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375948 : Forces 13 101 14 [1,3,0,12,10,11,9,8,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step301330 : Forces 13 101 13 [1,3,0,12,10,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301331 : Forces 13 101 13 [1,3,0,0,10,11,9,8,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208836 : Forces 13 101 12 [1,3,0,0,10,11,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301329⟩, step301330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208837 : Forces 13 101 12 [1,3,0,0,10,0,9,8,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step132319 : Forces 13 101 11 [1,3,0,0,10,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208834⟩, step208835⟩, True.intro⟩, step208836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208838 : Forces 13 101 12 [1,3,0,0,0,10,9,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208839 : Forces 13 101 12 [1,3,11,0,0,10,9,8,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step301332 : Forces 13 101 13 [1,3,0,11,0,10,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301333 : Forces 13 101 13 [1,3,12,11,0,10,9,8,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step301334 : Forces 13 101 13 [1,3,0,11,12,10,9,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step301335 : Forces 13 101 13 [1,3,0,11,0,10,9,8,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208840 : Forces 13 101 12 [1,3,0,11,0,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301333⟩, True.intro⟩, step301334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301336 : Forces 13 101 13 [1,3,0,0,11,10,9,8,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375949 : Forces 13 101 14 [1,3,12,0,11,10,9,8,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450637 : Forces 13 101 19 [1,3,12,13,11,10,9,8,6,0,5,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450638 : Forces 13 101 19 [1,3,12,13,11,10,9,8,6,18,5,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step449769 : Forces 13 101 18 [1,3,12,13,11,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step450637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446324 : Forces 13 101 17 [1,3,12,13,11,10,9,8,6,0,5,2] [] Required := by
  refine advance 6 8 ?_ step449769
  decide +kernel

theorem step437955 : Forces 13 101 16 [1,3,12,13,11,10,9,8,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step446324
  decide +kernel

theorem step417290 : Forces 13 101 15 [1,3,12,13,11,10,9,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step437955
  decide +kernel

theorem step375950 : Forces 13 101 14 [1,3,12,13,11,10,9,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417290
  decide +kernel

theorem step375951 : Forces 13 101 14 [1,3,12,0,11,10,9,8,6,13,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step301337 : Forces 13 101 13 [1,3,12,0,11,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step375949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301338 : Forces 13 101 13 [1,3,0,12,11,10,9,8,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step301339 : Forces 13 101 13 [1,3,0,0,11,10,9,8,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208841 : Forces 13 101 12 [1,3,0,0,11,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step301336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301337⟩, step301338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208842 : Forces 13 101 12 [1,3,0,0,0,10,9,8,6,11,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step132320 : Forces 13 101 11 [1,3,0,0,0,10,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step208838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208839⟩, step208840⟩, step208841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132321 : Forces 13 101 11 [1,3,0,0,0,0,9,8,6,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step72703 : Forces 13 101 10 [1,3,0,0,0,0,9,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step132316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132317⟩, step132318⟩, step132319⟩, step132320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72704 : Forces 13 101 10 [1,3,0,0,0,0,0,8,6,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33678 : Forces 13 101 9 [1,3,0,0,0,0,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step72698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72699⟩, step72700⟩, step72701⟩, step72702⟩, step72703⟩, True.intro⟩, True.intro⟩, step72704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33679 : Forces 13 101 9 [1,3,0,0,0,0,0,0,6,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step6848 : Forces 13 101 7 [1,3,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x9a279a59218c6)] ?_
  decide +kernel

theorem step909 : Forces 13 101 5 [1,0,3,0,0,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d344f1483162882),(1,p 0x6596534d13cd1083122082),(1,p 0x196534d13cd14840e1882)] ?_
  decide +kernel

theorem step910 : Forces 13 101 5 [1,4,3,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(161,p 0x32cb2aaa9a268c41862083102),(323,p 0x32cb2aa689e68a41852082902),(322,p 0x32caaaa689e58a41842082102),(162,p 0x32caa9a279a48841842082102),(645,p 0x32baa9a279a48841842082102),(1613,p 0xcaa9a279a294a),(645,p 0x2a9a279a294a)] ?_
  decide +kernel

theorem step911 : Forces 13 101 5 [1,0,3,4,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(179,p 0x32cb2caa9a241481ca3162882),(90,p 0x32cb2aa689e39481ca3162882),(18,p 0x32cb2aa689e314818a3122082),(788,p 0x32cb2aa689a314818a3122082),(90,p 0x32cb29a689a314818a3122082),(18,p 0x32caa9a689a314818a3122082),(376,p 0x32ca69a6896294814a3122082),(18,p 0x32ca68a2896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step2797 : Forces 13 101 6 [1,0,3,0,4,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f1483162882),(1,p 0x32cb29a688e628d1083122082),(1,p 0xcb29a689e318a14840e1882)] ?_
  decide +kernel

theorem step2798 : Forces 13 101 6 [1,5,3,0,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(286,p 0x196595d544831468a41852082902),(571,p 0x1965955344831468a41852082902),(286,p 0x1965955344831458a41852082902),(190,p 0xcaa9a289a318a),(857,p 0xcaa9a279a318a),(191,p 0x32aa689e318c),(190,p 0x195494a439ce)] ?_
  decide +kernel

theorem step2799 : Forces 13 101 6 [1,0,3,5,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb29a6418a1cc4162882),(1,p 0xcb2ca69a2398a18c4122082),(1,p 0x6594d344f18c50e1882)] ?_
  decide +kernel

end Pure13L101
