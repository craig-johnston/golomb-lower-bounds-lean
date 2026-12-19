import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33118 : Forces 13 101 9 [1,3,0,6,0,0,0,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step33119 : Forces 13 101 9 [1,3,8,6,0,0,0,0,5,0,7,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step129108 : Forces 13 101 11 [1,3,0,6,8,0,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step129109 : Forces 13 101 11 [1,3,10,6,8,0,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step203787 : Forces 13 101 12 [1,3,0,6,8,10,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step203788 : Forces 13 101 12 [1,3,11,6,8,10,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step294501 : Forces 13 101 13 [1,3,0,6,8,10,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294502 : Forces 13 101 13 [1,3,12,6,8,10,11,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step372691 : Forces 13 101 14 [1,3,0,6,8,10,11,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372692 : Forces 13 101 14 [1,3,13,6,8,10,11,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372693 : Forces 13 101 14 [1,3,0,6,8,10,11,12,5,13,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step294503 : Forces 13 101 13 [1,3,0,6,8,10,11,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294504 : Forces 13 101 13 [1,3,0,6,8,10,11,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step203789 : Forces 13 101 12 [1,3,0,6,8,10,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294503⟩, True.intro⟩, step294504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294505 : Forces 13 101 13 [1,3,0,6,8,10,0,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294506 : Forces 13 101 13 [1,3,12,6,8,10,0,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step372694 : Forces 13 101 14 [1,3,0,6,8,10,12,11,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372695 : Forces 13 101 14 [1,3,13,6,8,10,12,11,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372696 : Forces 13 101 14 [1,3,0,6,8,10,12,11,5,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step294507 : Forces 13 101 13 [1,3,0,6,8,10,12,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step372694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294508 : Forces 13 101 13 [1,3,0,6,8,10,0,11,5,12,7,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step203790 : Forces 13 101 12 [1,3,0,6,8,10,0,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step294505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294507⟩, True.intro⟩, True.intro⟩, step294508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203791 : Forces 13 101 12 [1,3,0,6,8,10,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step129110 : Forces 13 101 11 [1,3,0,6,8,10,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step203787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203789⟩, step203790⟩, True.intro⟩, step203791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203792 : Forces 13 101 12 [1,3,0,6,8,0,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203793 : Forces 13 101 12 [1,3,11,6,8,0,10,0,5,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step294509 : Forces 13 101 13 [1,3,0,6,8,11,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294510 : Forces 13 101 13 [1,3,12,6,8,11,10,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step372697 : Forces 13 101 14 [1,3,0,6,8,11,10,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372698 : Forces 13 101 14 [1,3,13,6,8,11,10,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372699 : Forces 13 101 14 [1,3,0,6,8,11,10,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step294511 : Forces 13 101 13 [1,3,0,6,8,11,10,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294512 : Forces 13 101 13 [1,3,0,6,8,11,10,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step203794 : Forces 13 101 12 [1,3,0,6,8,11,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294511⟩, True.intro⟩, step294512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294513 : Forces 13 101 13 [1,3,0,6,8,0,10,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294514 : Forces 13 101 13 [1,3,12,6,8,0,10,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294515 : Forces 13 101 13 [1,3,0,6,8,12,10,11,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step294516 : Forces 13 101 13 [1,3,0,6,8,0,10,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step203795 : Forces 13 101 12 [1,3,0,6,8,0,10,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step294513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294514⟩, True.intro⟩, True.intro⟩, step294515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294517 : Forces 13 101 13 [1,3,0,6,8,0,10,0,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294518 : Forces 13 101 13 [1,3,12,6,8,0,10,0,5,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step294519 : Forces 13 101 13 [1,3,0,6,8,12,10,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step372700 : Forces 13 101 14 [1,3,0,6,8,0,10,12,5,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step372701 : Forces 13 101 14 [1,3,13,6,8,0,10,12,5,11,7,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step372702 : Forces 13 101 14 [1,3,0,6,8,13,10,12,5,11,7,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step294520 : Forces 13 101 13 [1,3,0,6,8,0,10,12,5,11,7,2] [] Required := by
  refine splitGap ?_ step372700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372701⟩, True.intro⟩, True.intro⟩, step372702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203796 : Forces 13 101 12 [1,3,0,6,8,0,10,0,5,11,7,2] [] Required := by
  refine splitGap ?_ step294517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294518⟩, True.intro⟩, True.intro⟩, step294519⟩, True.intro⟩, step294520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129111 : Forces 13 101 11 [1,3,0,6,8,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step203792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203793⟩, True.intro⟩, True.intro⟩, step203794⟩, True.intro⟩, step203795⟩, True.intro⟩, step203796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203797 : Forces 13 101 12 [1,3,0,6,8,0,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203798 : Forces 13 101 12 [1,3,11,6,8,0,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294521 : Forces 13 101 13 [1,3,0,6,8,11,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294522 : Forces 13 101 13 [1,3,12,6,8,11,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372703 : Forces 13 101 14 [1,3,0,6,8,11,12,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372704 : Forces 13 101 14 [1,3,13,6,8,11,12,10,5,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step372705 : Forces 13 101 14 [1,3,0,6,8,11,12,10,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step294523 : Forces 13 101 13 [1,3,0,6,8,11,12,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294524 : Forces 13 101 13 [1,3,0,6,8,11,0,10,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step203799 : Forces 13 101 12 [1,3,0,6,8,11,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294523⟩, True.intro⟩, True.intro⟩, step294524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294525 : Forces 13 101 13 [1,3,0,6,8,0,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294526 : Forces 13 101 13 [1,3,12,6,8,0,11,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294527 : Forces 13 101 13 [1,3,0,6,8,12,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step294528 : Forces 13 101 13 [1,3,0,6,8,0,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step203800 : Forces 13 101 12 [1,3,0,6,8,0,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294526⟩, True.intro⟩, True.intro⟩, step294527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294529 : Forces 13 101 13 [1,3,0,6,8,0,0,10,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step294530 : Forces 13 101 13 [1,3,12,6,8,0,0,10,5,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step294531 : Forces 13 101 13 [1,3,0,6,8,12,0,10,5,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step294532 : Forces 13 101 13 [1,3,0,6,8,0,12,10,5,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step203801 : Forces 13 101 12 [1,3,0,6,8,0,0,10,5,11,7,2] [] Required := by
  refine splitGap ?_ step294529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294530⟩, True.intro⟩, True.intro⟩, step294531⟩, step294532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129112 : Forces 13 101 11 [1,3,0,6,8,0,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step203797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203798⟩, True.intro⟩, True.intro⟩, step203799⟩, step203800⟩, True.intro⟩, True.intro⟩, step203801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203802 : Forces 13 101 12 [1,3,0,6,8,0,0,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step203803 : Forces 13 101 12 [1,3,11,6,8,0,0,0,5,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step203804 : Forces 13 101 12 [1,3,0,6,8,11,0,0,5,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294533 : Forces 13 101 13 [1,3,0,6,8,0,11,0,5,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294534 : Forces 13 101 13 [1,3,12,6,8,0,11,0,5,10,7,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step372706 : Forces 13 101 14 [1,3,0,6,8,12,11,0,5,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step372707 : Forces 13 101 14 [1,3,13,6,8,12,11,0,5,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step372708 : Forces 13 101 14 [1,3,0,6,8,12,11,13,5,10,7,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step294535 : Forces 13 101 13 [1,3,0,6,8,12,11,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step372706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294536 : Forces 13 101 13 [1,3,0,6,8,0,11,12,5,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203805 : Forces 13 101 12 [1,3,0,6,8,0,11,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step294533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294534⟩, True.intro⟩, True.intro⟩, step294535⟩, True.intro⟩, step294536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294537 : Forces 13 101 13 [1,3,0,6,8,0,0,11,5,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step294538 : Forces 13 101 13 [1,3,12,6,8,0,0,11,5,10,7,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step294539 : Forces 13 101 13 [1,3,0,6,8,12,0,11,5,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step294540 : Forces 13 101 13 [1,3,0,6,8,0,12,11,5,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step203806 : Forces 13 101 12 [1,3,0,6,8,0,0,11,5,10,7,2] [] Required := by
  refine splitGap ?_ step294537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294538⟩, True.intro⟩, True.intro⟩, step294539⟩, step294540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129113 : Forces 13 101 11 [1,3,0,6,8,0,0,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step203802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203803⟩, True.intro⟩, True.intro⟩, step203804⟩, step203805⟩, step203806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71098 : Forces 13 101 10 [1,3,0,6,8,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129109⟩, True.intro⟩, True.intro⟩, step129110⟩, step129111⟩, step129112⟩, True.intro⟩, step129113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33120 : Forces 13 101 9 [1,3,0,6,8,0,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71098
  decide +kernel

theorem step129114 : Forces 13 101 11 [1,3,0,6,0,8,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step129115 : Forces 13 101 11 [1,3,10,6,0,8,0,0,5,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce61a2948)] ?_
  decide +kernel

theorem step203807 : Forces 13 101 12 [1,3,0,6,10,8,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step203808 : Forces 13 101 12 [1,3,11,6,10,8,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step294541 : Forces 13 101 13 [1,3,0,6,10,8,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294542 : Forces 13 101 13 [1,3,12,6,10,8,11,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step372709 : Forces 13 101 14 [1,3,0,6,10,8,11,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372710 : Forces 13 101 14 [1,3,13,6,10,8,11,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372711 : Forces 13 101 14 [1,3,0,6,10,8,11,12,5,13,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step294543 : Forces 13 101 13 [1,3,0,6,10,8,11,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294544 : Forces 13 101 13 [1,3,0,6,10,8,11,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step203809 : Forces 13 101 12 [1,3,0,6,10,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294543⟩, True.intro⟩, step294544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203810 : Forces 13 101 12 [1,3,0,6,10,8,0,11,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step203811 : Forces 13 101 12 [1,3,0,6,10,8,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step129116 : Forces 13 101 11 [1,3,0,6,10,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step203807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203809⟩, step203810⟩, True.intro⟩, step203811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203812 : Forces 13 101 12 [1,3,0,6,0,8,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step294545 : Forces 13 101 13 [1,3,11,6,0,8,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step294546 : Forces 13 101 13 [1,3,11,6,12,8,10,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step294547 : Forces 13 101 13 [1,3,11,6,0,8,10,12,5,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step294548 : Forces 13 101 13 [1,3,11,6,0,8,10,0,5,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step203813 : Forces 13 101 12 [1,3,11,6,0,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294546⟩, True.intro⟩, True.intro⟩, step294547⟩, True.intro⟩, step294548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294549 : Forces 13 101 13 [1,3,0,6,11,8,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294550 : Forces 13 101 13 [1,3,12,6,11,8,10,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step294551 : Forces 13 101 13 [1,3,0,6,11,8,10,12,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294552 : Forces 13 101 13 [1,3,0,6,11,8,10,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step203814 : Forces 13 101 12 [1,3,0,6,11,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294551⟩, True.intro⟩, step294552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294553 : Forces 13 101 13 [1,3,0,6,0,8,10,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294554 : Forces 13 101 13 [1,3,12,6,0,8,10,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294555 : Forces 13 101 13 [1,3,0,6,12,8,10,11,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step294556 : Forces 13 101 13 [1,3,0,6,0,8,10,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step203815 : Forces 13 101 12 [1,3,0,6,0,8,10,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step294553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294554⟩, True.intro⟩, step294555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203816 : Forces 13 101 12 [1,3,0,6,0,8,10,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step129117 : Forces 13 101 11 [1,3,0,6,0,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step203812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203813⟩, True.intro⟩, step203814⟩, True.intro⟩, True.intro⟩, step203815⟩, True.intro⟩, step203816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203817 : Forces 13 101 12 [1,3,0,6,0,8,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203818 : Forces 13 101 12 [1,3,11,6,0,8,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294557 : Forces 13 101 13 [1,3,0,6,11,8,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294558 : Forces 13 101 13 [1,3,12,6,11,8,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372712 : Forces 13 101 14 [1,3,0,6,11,8,12,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372713 : Forces 13 101 14 [1,3,13,6,11,8,12,10,5,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step372714 : Forces 13 101 14 [1,3,0,6,11,8,12,10,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step294559 : Forces 13 101 13 [1,3,0,6,11,8,12,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294560 : Forces 13 101 13 [1,3,0,6,11,8,0,10,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step203819 : Forces 13 101 12 [1,3,0,6,11,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294559⟩, True.intro⟩, True.intro⟩, step294560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294561 : Forces 13 101 13 [1,3,0,6,0,8,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294562 : Forces 13 101 13 [1,3,12,6,0,8,11,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294563 : Forces 13 101 13 [1,3,0,6,12,8,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step294564 : Forces 13 101 13 [1,3,0,6,0,8,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step203820 : Forces 13 101 12 [1,3,0,6,0,8,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294562⟩, True.intro⟩, step294563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294565 : Forces 13 101 13 [1,3,0,6,0,8,0,10,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step294566 : Forces 13 101 13 [1,3,12,6,0,8,0,10,5,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step294567 : Forces 13 101 13 [1,3,0,6,12,8,0,10,5,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step294568 : Forces 13 101 13 [1,3,0,6,0,8,12,10,5,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step203821 : Forces 13 101 12 [1,3,0,6,0,8,0,10,5,11,7,2] [] Required := by
  refine splitGap ?_ step294565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294566⟩, True.intro⟩, step294567⟩, True.intro⟩, step294568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129118 : Forces 13 101 11 [1,3,0,6,0,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step203817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203818⟩, True.intro⟩, step203819⟩, True.intro⟩, step203820⟩, True.intro⟩, True.intro⟩, step203821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203822 : Forces 13 101 12 [1,3,0,6,0,8,0,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203823 : Forces 13 101 12 [1,3,11,6,0,8,0,0,5,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step203824 : Forces 13 101 12 [1,3,0,6,11,8,0,0,5,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step203825 : Forces 13 101 12 [1,3,0,6,0,8,11,0,5,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step203826 : Forces 13 101 12 [1,3,0,6,0,8,0,11,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129119 : Forces 13 101 11 [1,3,0,6,0,8,0,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step203822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203823⟩, True.intro⟩, step203824⟩, True.intro⟩, step203825⟩, step203826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71099 : Forces 13 101 10 [1,3,0,6,0,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129115⟩, True.intro⟩, step129116⟩, True.intro⟩, step129117⟩, step129118⟩, True.intro⟩, step129119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33121 : Forces 13 101 9 [1,3,0,6,0,8,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71099
  decide +kernel

theorem step129120 : Forces 13 101 11 [1,3,0,6,0,0,8,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step129121 : Forces 13 101 11 [1,3,10,6,0,0,8,0,5,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step203827 : Forces 13 101 12 [1,3,0,6,10,0,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203828 : Forces 13 101 12 [1,3,11,6,10,0,8,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step294569 : Forces 13 101 13 [1,3,0,6,10,11,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294570 : Forces 13 101 13 [1,3,12,6,10,11,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step372715 : Forces 13 101 14 [1,3,0,6,10,11,8,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372716 : Forces 13 101 14 [1,3,13,6,10,11,8,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372717 : Forces 13 101 14 [1,3,0,6,10,11,8,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step294571 : Forces 13 101 13 [1,3,0,6,10,11,8,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294572 : Forces 13 101 13 [1,3,0,6,10,11,8,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step203829 : Forces 13 101 12 [1,3,0,6,10,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294571⟩, True.intro⟩, step294572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203830 : Forces 13 101 12 [1,3,0,6,10,0,8,11,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step203831 : Forces 13 101 12 [1,3,0,6,10,0,8,0,5,11,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129122 : Forces 13 101 11 [1,3,0,6,10,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step203827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203828⟩, True.intro⟩, True.intro⟩, step203829⟩, True.intro⟩, step203830⟩, True.intro⟩, step203831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203832 : Forces 13 101 12 [1,3,0,6,0,10,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step294573 : Forces 13 101 13 [1,3,11,6,0,10,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step294574 : Forces 13 101 13 [1,3,11,6,12,10,8,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step294575 : Forces 13 101 13 [1,3,11,6,0,10,8,12,5,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step294576 : Forces 13 101 13 [1,3,11,6,0,10,8,0,5,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step203833 : Forces 13 101 12 [1,3,11,6,0,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294574⟩, True.intro⟩, True.intro⟩, step294575⟩, True.intro⟩, step294576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294577 : Forces 13 101 13 [1,3,0,6,11,10,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294578 : Forces 13 101 13 [1,3,12,6,11,10,8,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step294579 : Forces 13 101 13 [1,3,0,6,11,10,8,12,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294580 : Forces 13 101 13 [1,3,0,6,11,10,8,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step203834 : Forces 13 101 12 [1,3,0,6,11,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294579⟩, True.intro⟩, step294580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294581 : Forces 13 101 13 [1,3,0,6,0,10,8,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294582 : Forces 13 101 13 [1,3,12,6,0,10,8,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294583 : Forces 13 101 13 [1,3,0,6,12,10,8,11,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step294584 : Forces 13 101 13 [1,3,0,6,0,10,8,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step203835 : Forces 13 101 12 [1,3,0,6,0,10,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step294581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294582⟩, True.intro⟩, step294583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203836 : Forces 13 101 12 [1,3,0,6,0,10,8,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step129123 : Forces 13 101 11 [1,3,0,6,0,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step203832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203833⟩, True.intro⟩, step203834⟩, True.intro⟩, True.intro⟩, step203835⟩, True.intro⟩, step203836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203837 : Forces 13 101 12 [1,3,0,6,0,0,8,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203838 : Forces 13 101 12 [1,3,11,6,0,0,8,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294585 : Forces 13 101 13 [1,3,0,6,11,0,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294586 : Forces 13 101 13 [1,3,12,6,11,0,8,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294587 : Forces 13 101 13 [1,3,0,6,11,12,8,10,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step294588 : Forces 13 101 13 [1,3,0,6,11,0,8,10,5,12,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step203839 : Forces 13 101 12 [1,3,0,6,11,0,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294586⟩, True.intro⟩, True.intro⟩, step294587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294589 : Forces 13 101 13 [1,3,0,6,0,11,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294590 : Forces 13 101 13 [1,3,12,6,0,11,8,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294591 : Forces 13 101 13 [1,3,0,6,12,11,8,10,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step294592 : Forces 13 101 13 [1,3,0,6,0,11,8,10,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step203840 : Forces 13 101 12 [1,3,0,6,0,11,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294590⟩, True.intro⟩, step294591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203841 : Forces 13 101 12 [1,3,0,6,0,0,8,10,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129124 : Forces 13 101 11 [1,3,0,6,0,0,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step203837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203838⟩, True.intro⟩, step203839⟩, step203840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203842 : Forces 13 101 12 [1,3,0,6,0,0,8,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step203843 : Forces 13 101 12 [1,3,11,6,0,0,8,0,5,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step203844 : Forces 13 101 12 [1,3,0,6,11,0,8,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step203845 : Forces 13 101 12 [1,3,0,6,0,11,8,0,5,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step203846 : Forces 13 101 12 [1,3,0,6,0,0,8,11,5,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129125 : Forces 13 101 11 [1,3,0,6,0,0,8,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step203842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203843⟩, True.intro⟩, step203844⟩, step203845⟩, True.intro⟩, step203846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71100 : Forces 13 101 10 [1,3,0,6,0,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129121⟩, True.intro⟩, step129122⟩, step129123⟩, True.intro⟩, step129124⟩, True.intro⟩, step129125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33122 : Forces 13 101 9 [1,3,0,6,0,0,8,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71100
  decide +kernel

theorem step129126 : Forces 13 101 11 [1,3,0,6,0,0,0,8,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step129127 : Forces 13 101 11 [1,3,10,6,0,0,0,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step203847 : Forces 13 101 12 [1,3,0,6,10,0,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203848 : Forces 13 101 12 [1,3,11,6,10,0,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step294593 : Forces 13 101 13 [1,3,0,6,10,11,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294594 : Forces 13 101 13 [1,3,12,6,10,11,0,8,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step415891 : Forces 13 101 15 [1,3,0,6,10,11,12,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415892 : Forces 13 101 15 [1,3,14,6,10,11,12,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step415893 : Forces 13 101 15 [1,3,0,6,10,11,12,8,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step372718 : Forces 13 101 14 [1,3,0,6,10,11,12,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294595 : Forces 13 101 13 [1,3,0,6,10,11,12,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372718
  decide +kernel

theorem step294596 : Forces 13 101 13 [1,3,0,6,10,11,0,8,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step203849 : Forces 13 101 12 [1,3,0,6,10,11,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294595⟩, True.intro⟩, True.intro⟩, step294596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294597 : Forces 13 101 13 [1,3,0,6,10,0,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294598 : Forces 13 101 13 [1,3,12,6,10,0,11,8,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step415894 : Forces 13 101 15 [1,3,0,6,10,12,11,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415895 : Forces 13 101 15 [1,3,14,6,10,12,11,8,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step415896 : Forces 13 101 15 [1,3,0,6,10,12,11,8,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step372719 : Forces 13 101 14 [1,3,0,6,10,12,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294599 : Forces 13 101 13 [1,3,0,6,10,12,11,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372719
  decide +kernel

theorem step294600 : Forces 13 101 13 [1,3,0,6,10,0,11,8,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step203850 : Forces 13 101 12 [1,3,0,6,10,0,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294598⟩, True.intro⟩, True.intro⟩, step294599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203851 : Forces 13 101 12 [1,3,0,6,10,0,0,8,5,11,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129128 : Forces 13 101 11 [1,3,0,6,10,0,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step203847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203848⟩, True.intro⟩, True.intro⟩, step203849⟩, step203850⟩, True.intro⟩, True.intro⟩, step203851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203852 : Forces 13 101 12 [1,3,0,6,0,10,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step294601 : Forces 13 101 13 [1,3,11,6,0,10,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step294602 : Forces 13 101 13 [1,3,11,6,12,10,0,8,5,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992730839439c8),(741,p 0x64c52462904c939839ca),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step294603 : Forces 13 101 13 [1,3,11,6,0,10,12,8,5,0,7,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step294604 : Forces 13 101 13 [1,3,11,6,0,10,0,8,5,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step203853 : Forces 13 101 12 [1,3,11,6,0,10,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294602⟩, True.intro⟩, step294603⟩, True.intro⟩, True.intro⟩, step294604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294605 : Forces 13 101 13 [1,3,0,6,11,10,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294606 : Forces 13 101 13 [1,3,12,6,11,10,0,8,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step415897 : Forces 13 101 15 [1,3,0,6,11,10,12,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415898 : Forces 13 101 15 [1,3,14,6,11,10,12,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step415899 : Forces 13 101 15 [1,3,0,6,11,10,12,8,5,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step372720 : Forces 13 101 14 [1,3,0,6,11,10,12,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294607 : Forces 13 101 13 [1,3,0,6,11,10,12,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372720
  decide +kernel

theorem step294608 : Forces 13 101 13 [1,3,0,6,11,10,0,8,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step203854 : Forces 13 101 12 [1,3,0,6,11,10,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294607⟩, True.intro⟩, True.intro⟩, step294608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294609 : Forces 13 101 13 [1,3,0,6,0,10,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294610 : Forces 13 101 13 [1,3,12,6,0,10,11,8,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step415900 : Forces 13 101 15 [1,3,0,6,12,10,11,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415901 : Forces 13 101 15 [1,3,14,6,12,10,11,8,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step415902 : Forces 13 101 15 [1,3,0,6,12,10,11,8,5,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step372721 : Forces 13 101 14 [1,3,0,6,12,10,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294611 : Forces 13 101 13 [1,3,0,6,12,10,11,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372721
  decide +kernel

theorem step294612 : Forces 13 101 13 [1,3,0,6,0,10,11,8,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step203855 : Forces 13 101 12 [1,3,0,6,0,10,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294610⟩, True.intro⟩, step294611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203856 : Forces 13 101 12 [1,3,0,6,0,10,0,8,5,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129129 : Forces 13 101 11 [1,3,0,6,0,10,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step203852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203853⟩, True.intro⟩, step203854⟩, True.intro⟩, step203855⟩, True.intro⟩, True.intro⟩, step203856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203857 : Forces 13 101 12 [1,3,0,6,0,0,10,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203858 : Forces 13 101 12 [1,3,11,6,0,0,10,8,5,0,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5247962948),(3333,p 0xa5287962948)] ?_
  decide +kernel

theorem step294613 : Forces 13 101 13 [1,3,0,6,11,0,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294614 : Forces 13 101 13 [1,3,12,6,11,0,10,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step294615 : Forces 13 101 13 [1,3,0,6,11,12,10,8,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step294616 : Forces 13 101 13 [1,3,0,6,11,0,10,8,5,12,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step203859 : Forces 13 101 12 [1,3,0,6,11,0,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294614⟩, True.intro⟩, True.intro⟩, step294615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294617 : Forces 13 101 13 [1,3,0,6,0,11,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294618 : Forces 13 101 13 [1,3,12,6,0,11,10,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step294619 : Forces 13 101 13 [1,3,0,6,12,11,10,8,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step294620 : Forces 13 101 13 [1,3,0,6,0,11,10,8,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step203860 : Forces 13 101 12 [1,3,0,6,0,11,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294618⟩, True.intro⟩, step294619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203861 : Forces 13 101 12 [1,3,0,6,0,0,10,8,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129130 : Forces 13 101 11 [1,3,0,6,0,0,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step203857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203858⟩, True.intro⟩, step203859⟩, step203860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129131 : Forces 13 101 11 [1,3,0,6,0,0,0,8,5,10,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step71101 : Forces 13 101 10 [1,3,0,6,0,0,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step129126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129127⟩, True.intro⟩, step129128⟩, step129129⟩, step129130⟩, True.intro⟩, True.intro⟩, step129131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33123 : Forces 13 101 9 [1,3,0,6,0,0,0,8,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71101
  decide +kernel

theorem step33124 : Forces 13 101 9 [1,3,0,6,0,0,0,0,5,8,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step14650 : Forces 13 101 8 [1,3,0,6,0,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step33118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33119⟩, True.intro⟩, step33120⟩, step33121⟩, step33122⟩, step33123⟩, True.intro⟩, step33124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14651 : Forces 13 101 8 [1,3,0,0,6,0,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33125 : Forces 13 101 9 [1,3,7,0,6,0,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step33126 : Forces 13 101 9 [1,3,7,8,6,0,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step33127 : Forces 13 101 9 [1,3,7,0,6,8,0,0,5,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478c41862083102),(715,p 0xcaa529244739c2108),(714,p 0x19294a2239ce),(714,p 0x64a52839ce)] ?_
  decide +kernel

theorem step71102 : Forces 13 101 10 [1,3,7,0,6,0,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step71103 : Forces 13 101 10 [1,3,7,9,6,0,8,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step294621 : Forces 13 101 13 [1,3,7,0,6,9,8,0,5,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step294622 : Forces 13 101 13 [1,3,7,12,6,9,8,0,5,0,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step294623 : Forces 13 101 13 [1,3,7,0,6,9,8,12,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294624 : Forces 13 101 13 [1,3,7,0,6,9,8,0,5,12,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step372722 : Forces 13 101 14 [1,3,7,0,6,9,8,0,5,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step372723 : Forces 13 101 14 [1,3,7,13,6,9,8,0,5,0,12,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step372724 : Forces 13 101 14 [1,3,7,0,6,9,8,13,5,0,12,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0x54a5242108)] ?_
  decide +kernel

theorem step372725 : Forces 13 101 14 [1,3,7,0,6,9,8,0,5,13,12,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step294625 : Forces 13 101 13 [1,3,7,0,6,9,8,0,5,0,12,2] [] Required := by
  refine splitGap ?_ step372722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372724⟩, True.intro⟩, step372725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203862 : Forces 13 101 12 [1,3,7,0,6,9,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step294621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294623⟩, True.intro⟩, step294624⟩, step294625⟩, True.intro⟩
  decide +kernel

theorem step129132 : Forces 13 101 11 [1,3,7,0,6,9,8,0,5,0,0,2] [] Required := by
  refine advance 0 3 ?_ step203862
  decide +kernel

theorem step71104 : Forces 13 101 10 [1,3,7,0,6,9,8,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step129132
  decide +kernel

theorem step71105 : Forces 13 101 10 [1,3,7,0,6,0,8,9,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step294626 : Forces 13 101 13 [1,3,7,0,6,0,8,0,5,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step294627 : Forces 13 101 13 [1,3,7,12,6,0,8,0,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step372726 : Forces 13 101 14 [1,3,7,0,6,12,8,0,5,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372727 : Forces 13 101 14 [1,3,7,13,6,12,8,0,5,9,0,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step372728 : Forces 13 101 14 [1,3,7,0,6,12,8,13,5,9,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step372729 : Forces 13 101 14 [1,3,7,0,6,12,8,0,5,9,13,2] [] Required := by
  refine priced 9 [(1,p 0xa94838841868a41852082902),(2,p 0x4210)] ?_
  decide +kernel

theorem step294628 : Forces 13 101 13 [1,3,7,0,6,12,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step372726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372728⟩, True.intro⟩, True.intro⟩, step372729⟩, True.intro⟩
  decide +kernel

theorem step294629 : Forces 13 101 13 [1,3,7,0,6,0,8,12,5,9,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a862d24c831468a41852082902),(385,p 0x64c5a862d244831458a41852082902),(1538,p 0xc5ac318c)] ?_
  decide +kernel

theorem step294630 : Forces 13 101 13 [1,3,7,0,6,0,8,0,5,9,12,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step203863 : Forces 13 101 12 [1,3,7,0,6,0,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step294626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294627⟩, True.intro⟩, step294628⟩, True.intro⟩, step294629⟩, True.intro⟩, True.intro⟩, step294630⟩, True.intro⟩
  decide +kernel

theorem step129133 : Forces 13 101 11 [1,3,7,0,6,0,8,0,5,9,0,2] [] Required := by
  refine advance 0 3 ?_ step203863
  decide +kernel

theorem step71106 : Forces 13 101 10 [1,3,7,0,6,0,8,0,5,9,0,2] [] Required := by
  refine advance 1 3 ?_ step129133
  decide +kernel

theorem step71107 : Forces 13 101 10 [1,3,7,0,6,0,8,0,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33128 : Forces 13 101 9 [1,3,7,0,6,0,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71103⟩, True.intro⟩, step71104⟩, True.intro⟩, step71105⟩, True.intro⟩, step71106⟩, step71107⟩, True.intro⟩
  decide +kernel

theorem step33129 : Forces 13 101 9 [1,3,7,0,6,0,0,8,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step33130 : Forces 13 101 9 [1,3,7,0,6,0,0,0,5,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544731468a41852082902),(1,p 0x316b2279a318a),(1,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step33131 : Forces 13 101 9 [1,3,7,0,6,0,0,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14652 : Forces 13 101 8 [1,3,7,0,6,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33126⟩, True.intro⟩, step33127⟩, step33128⟩, step33129⟩, True.intro⟩, step33130⟩, step33131⟩, True.intro⟩
  decide +kernel

end Pure13L101
