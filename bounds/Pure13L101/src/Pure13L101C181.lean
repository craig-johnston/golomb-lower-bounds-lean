import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24524 : Forces 13 101 9 [1,2,0,0,6,0,0,7,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step24525 : Forces 13 101 9 [1,2,8,0,6,0,0,7,0,0,5,4] [] Required := by
  refine priced 11 [(1,p 0x32c96941344831468a41852082902),(1,p 0x2e4a524463182108),(1,p 0x2a4a523c63182108),(1,p 0x25291e318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step106317 : Forces 13 101 11 [1,2,0,8,6,0,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106318 : Forces 13 101 11 [1,2,10,8,6,0,0,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step171834 : Forces 13 101 12 [1,2,0,8,6,10,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171835 : Forces 13 101 12 [1,2,11,8,6,10,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step259668 : Forces 13 101 13 [1,2,0,8,6,10,11,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259669 : Forces 13 101 13 [1,2,12,8,6,10,11,7,0,0,5,4] [] Required := by
  refine collision 1 5 5 8 28 ?_
  decide +kernel

theorem step351873 : Forces 13 101 14 [1,2,0,8,6,10,11,7,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351874 : Forces 13 101 14 [1,2,13,8,6,10,11,7,12,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step351875 : Forces 13 101 14 [1,2,0,8,6,10,11,7,12,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step259670 : Forces 13 101 13 [1,2,0,8,6,10,11,7,12,0,5,4] [] Required := by
  refine splitGap ?_ step351873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259671 : Forces 13 101 13 [1,2,0,8,6,10,11,7,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171836 : Forces 13 101 12 [1,2,0,8,6,10,11,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step259668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259670⟩, step259671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259672 : Forces 13 101 13 [1,2,0,8,6,10,0,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259673 : Forces 13 101 13 [1,2,12,8,6,10,0,7,11,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step351876 : Forces 13 101 14 [1,2,0,8,6,10,12,7,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351877 : Forces 13 101 14 [1,2,13,8,6,10,12,7,11,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step351878 : Forces 13 101 14 [1,2,0,8,6,10,12,7,11,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step259674 : Forces 13 101 13 [1,2,0,8,6,10,12,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step351876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351879 : Forces 13 101 14 [1,2,0,8,6,10,0,7,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step351880 : Forces 13 101 14 [1,2,13,8,6,10,0,7,11,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step351881 : Forces 13 101 14 [1,2,0,8,6,10,13,7,11,12,5,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step259675 : Forces 13 101 13 [1,2,0,8,6,10,0,7,11,12,5,4] [] Required := by
  refine splitGap ?_ step351879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171837 : Forces 13 101 12 [1,2,0,8,6,10,0,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step259672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259674⟩, True.intro⟩, True.intro⟩, step259675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171838 : Forces 13 101 12 [1,2,0,8,6,10,0,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106319 : Forces 13 101 11 [1,2,0,8,6,10,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171836⟩, True.intro⟩, step171837⟩, step171838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171839 : Forces 13 101 12 [1,2,0,8,6,0,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171840 : Forces 13 101 12 [1,2,11,8,6,0,10,7,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step171841 : Forces 13 101 12 [1,2,0,8,6,11,10,7,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step259676 : Forces 13 101 13 [1,2,0,8,6,0,10,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259677 : Forces 13 101 13 [1,2,12,8,6,0,10,7,11,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step259678 : Forces 13 101 13 [1,2,0,8,6,12,10,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259679 : Forces 13 101 13 [1,2,0,8,6,0,10,7,11,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step171842 : Forces 13 101 12 [1,2,0,8,6,0,10,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step259676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259677⟩, True.intro⟩, True.intro⟩, step259678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259680 : Forces 13 101 13 [1,2,0,8,6,0,10,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259681 : Forces 13 101 13 [1,2,12,8,6,0,10,7,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step351882 : Forces 13 101 14 [1,2,0,8,6,12,10,7,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351883 : Forces 13 101 14 [1,2,13,8,6,12,10,7,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351884 : Forces 13 101 14 [1,2,0,8,6,12,10,7,13,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step259682 : Forces 13 101 13 [1,2,0,8,6,12,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step351882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351885 : Forces 13 101 14 [1,2,0,8,6,0,10,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351886 : Forces 13 101 14 [1,2,13,8,6,0,10,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351887 : Forces 13 101 14 [1,2,0,8,6,13,10,7,12,11,5,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step259683 : Forces 13 101 13 [1,2,0,8,6,0,10,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step351885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351886⟩, True.intro⟩, True.intro⟩, step351887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171843 : Forces 13 101 12 [1,2,0,8,6,0,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step259680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259681⟩, True.intro⟩, True.intro⟩, step259682⟩, True.intro⟩, True.intro⟩, step259683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106320 : Forces 13 101 11 [1,2,0,8,6,0,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171840⟩, True.intro⟩, True.intro⟩, step171841⟩, True.intro⟩, True.intro⟩, step171842⟩, step171843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171844 : Forces 13 101 12 [1,2,0,8,6,0,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171845 : Forces 13 101 12 [1,2,11,8,6,0,0,7,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step171846 : Forces 13 101 12 [1,2,0,8,6,11,0,7,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step259684 : Forces 13 101 13 [1,2,0,8,6,0,11,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259685 : Forces 13 101 13 [1,2,12,8,6,0,11,7,10,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step259686 : Forces 13 101 13 [1,2,0,8,6,12,11,7,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259687 : Forces 13 101 13 [1,2,0,8,6,0,11,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171847 : Forces 13 101 12 [1,2,0,8,6,0,11,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step259684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259685⟩, True.intro⟩, True.intro⟩, step259686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259688 : Forces 13 101 13 [1,2,0,8,6,0,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step259689 : Forces 13 101 13 [1,2,12,8,6,0,0,7,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step259690 : Forces 13 101 13 [1,2,0,8,6,12,0,7,10,11,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step259691 : Forces 13 101 13 [1,2,0,8,6,0,12,7,10,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step171848 : Forces 13 101 12 [1,2,0,8,6,0,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step259688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259689⟩, True.intro⟩, True.intro⟩, step259690⟩, step259691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106321 : Forces 13 101 11 [1,2,0,8,6,0,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step171844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171845⟩, True.intro⟩, True.intro⟩, step171846⟩, step171847⟩, True.intro⟩, True.intro⟩, step171848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171849 : Forces 13 101 12 [1,2,0,8,6,0,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step171850 : Forces 13 101 12 [1,2,11,8,6,0,0,7,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step259692 : Forces 13 101 13 [1,2,0,8,6,11,0,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259693 : Forces 13 101 13 [1,2,12,8,6,11,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259694 : Forces 13 101 13 [1,2,0,8,6,11,12,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step259695 : Forces 13 101 13 [1,2,0,8,6,11,0,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step171851 : Forces 13 101 12 [1,2,0,8,6,11,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step259692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259694⟩, True.intro⟩, step259695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259696 : Forces 13 101 13 [1,2,0,8,6,0,11,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259697 : Forces 13 101 13 [1,2,12,8,6,0,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259698 : Forces 13 101 13 [1,2,0,8,6,12,11,7,0,10,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259699 : Forces 13 101 13 [1,2,0,8,6,0,11,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step171852 : Forces 13 101 12 [1,2,0,8,6,0,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step259696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259697⟩, True.intro⟩, True.intro⟩, step259698⟩, True.intro⟩, True.intro⟩, step259699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259700 : Forces 13 101 13 [1,2,0,8,6,0,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step259701 : Forces 13 101 13 [1,2,12,8,6,0,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259702 : Forces 13 101 13 [1,2,0,8,6,12,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step259703 : Forces 13 101 13 [1,2,0,8,6,0,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171853 : Forces 13 101 12 [1,2,0,8,6,0,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step259700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259701⟩, True.intro⟩, True.intro⟩, step259702⟩, step259703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106322 : Forces 13 101 11 [1,2,0,8,6,0,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step171849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171850⟩, True.intro⟩, True.intro⟩, step171851⟩, step171852⟩, True.intro⟩, step171853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54970 : Forces 13 101 10 [1,2,0,8,6,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106318⟩, True.intro⟩, True.intro⟩, step106319⟩, step106320⟩, True.intro⟩, step106321⟩, step106322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24526 : Forces 13 101 9 [1,2,0,8,6,0,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54970
  decide +kernel

theorem step106323 : Forces 13 101 11 [1,2,0,0,6,8,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step106324 : Forces 13 101 11 [1,2,10,0,6,8,0,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step171854 : Forces 13 101 12 [1,2,0,10,6,8,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171855 : Forces 13 101 12 [1,2,11,10,6,8,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step259704 : Forces 13 101 13 [1,2,0,10,6,8,11,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259705 : Forces 13 101 13 [1,2,12,10,6,8,11,7,0,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step259706 : Forces 13 101 13 [1,2,0,10,6,8,11,7,12,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step351888 : Forces 13 101 14 [1,2,0,10,6,8,11,7,0,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351889 : Forces 13 101 14 [1,2,13,10,6,8,11,7,0,12,5,4] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step351890 : Forces 13 101 14 [1,2,0,10,6,8,11,7,13,12,5,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step259707 : Forces 13 101 13 [1,2,0,10,6,8,11,7,0,12,5,4] [] Required := by
  refine splitGap ?_ step351888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171856 : Forces 13 101 12 [1,2,0,10,6,8,11,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step259704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259706⟩, step259707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259708 : Forces 13 101 13 [1,2,0,10,6,8,0,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259709 : Forces 13 101 13 [1,2,12,10,6,8,0,7,11,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step351891 : Forces 13 101 14 [1,2,0,10,6,8,12,7,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351892 : Forces 13 101 14 [1,2,13,10,6,8,12,7,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step351893 : Forces 13 101 14 [1,2,0,10,6,8,12,7,11,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step259710 : Forces 13 101 13 [1,2,0,10,6,8,12,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step351891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351894 : Forces 13 101 14 [1,2,0,10,6,8,0,7,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step351895 : Forces 13 101 14 [1,2,13,10,6,8,0,7,11,12,5,4] [] Required := by
  refine collision 0 5 8 12 32 ?_
  decide +kernel

theorem step351896 : Forces 13 101 14 [1,2,0,10,6,8,13,7,11,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step259711 : Forces 13 101 13 [1,2,0,10,6,8,0,7,11,12,5,4] [] Required := by
  refine splitGap ?_ step351894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171857 : Forces 13 101 12 [1,2,0,10,6,8,0,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step259708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259710⟩, True.intro⟩, True.intro⟩, step259711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171858 : Forces 13 101 12 [1,2,0,10,6,8,0,7,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106325 : Forces 13 101 11 [1,2,0,10,6,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171856⟩, True.intro⟩, step171857⟩, step171858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171859 : Forces 13 101 12 [1,2,0,0,6,8,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step171860 : Forces 13 101 12 [1,2,11,0,6,8,10,7,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step171861 : Forces 13 101 12 [1,2,0,11,6,8,10,7,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step171862 : Forces 13 101 12 [1,2,0,0,6,8,10,7,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259712 : Forces 13 101 13 [1,2,0,0,6,8,10,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step259713 : Forces 13 101 13 [1,2,12,0,6,8,10,7,0,11,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step259714 : Forces 13 101 13 [1,2,0,12,6,8,10,7,0,11,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step351897 : Forces 13 101 14 [1,2,0,0,6,8,10,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step351898 : Forces 13 101 14 [1,2,13,0,6,8,10,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351899 : Forces 13 101 14 [1,2,0,13,6,8,10,7,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step259715 : Forces 13 101 13 [1,2,0,0,6,8,10,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step351897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351898⟩, step351899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171863 : Forces 13 101 12 [1,2,0,0,6,8,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step259712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259713⟩, step259714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106326 : Forces 13 101 11 [1,2,0,0,6,8,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171860⟩, step171861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171862⟩, step171863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171864 : Forces 13 101 12 [1,2,0,0,6,8,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step171865 : Forces 13 101 12 [1,2,11,0,6,8,0,7,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step171866 : Forces 13 101 12 [1,2,0,11,6,8,0,7,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step259716 : Forces 13 101 13 [1,2,0,0,6,8,11,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step259717 : Forces 13 101 13 [1,2,12,0,6,8,11,7,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step259718 : Forces 13 101 13 [1,2,0,12,6,8,11,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259719 : Forces 13 101 13 [1,2,0,0,6,8,11,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171867 : Forces 13 101 12 [1,2,0,0,6,8,11,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step259716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259717⟩, step259718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259720 : Forces 13 101 13 [1,2,0,0,6,8,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step259721 : Forces 13 101 13 [1,2,12,0,6,8,0,7,10,11,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step259722 : Forces 13 101 13 [1,2,0,12,6,8,0,7,10,11,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step259723 : Forces 13 101 13 [1,2,0,0,6,8,12,7,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step171868 : Forces 13 101 12 [1,2,0,0,6,8,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step259720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259721⟩, step259722⟩, True.intro⟩, True.intro⟩, step259723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106327 : Forces 13 101 11 [1,2,0,0,6,8,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step171864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171865⟩, step171866⟩, True.intro⟩, True.intro⟩, step171867⟩, True.intro⟩, True.intro⟩, step171868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171869 : Forces 13 101 12 [1,2,0,0,6,8,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step171870 : Forces 13 101 12 [1,2,11,0,6,8,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step259724 : Forces 13 101 13 [1,2,0,11,6,8,0,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259725 : Forces 13 101 13 [1,2,12,11,6,8,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259726 : Forces 13 101 13 [1,2,0,11,6,8,12,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step259727 : Forces 13 101 13 [1,2,0,11,6,8,0,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step171871 : Forces 13 101 12 [1,2,0,11,6,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step259724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259726⟩, True.intro⟩, step259727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171872 : Forces 13 101 12 [1,2,0,0,6,8,11,7,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step259728 : Forces 13 101 13 [1,2,0,0,6,8,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step259729 : Forces 13 101 13 [1,2,12,0,6,8,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259730 : Forces 13 101 13 [1,2,0,12,6,8,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step259731 : Forces 13 101 13 [1,2,0,0,6,8,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171873 : Forces 13 101 12 [1,2,0,0,6,8,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step259728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259729⟩, step259730⟩, True.intro⟩, True.intro⟩, step259731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106328 : Forces 13 101 11 [1,2,0,0,6,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step171869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171870⟩, step171871⟩, True.intro⟩, True.intro⟩, step171872⟩, True.intro⟩, step171873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54971 : Forces 13 101 10 [1,2,0,0,6,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106324⟩, step106325⟩, True.intro⟩, True.intro⟩, step106326⟩, True.intro⟩, step106327⟩, step106328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24527 : Forces 13 101 9 [1,2,0,0,6,8,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54971
  decide +kernel

theorem step106329 : Forces 13 101 11 [1,2,0,0,6,0,8,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step106330 : Forces 13 101 11 [1,2,10,0,6,0,8,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step171874 : Forces 13 101 12 [1,2,0,10,6,0,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171875 : Forces 13 101 12 [1,2,11,10,6,0,8,7,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step259732 : Forces 13 101 13 [1,2,0,10,6,11,8,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259733 : Forces 13 101 13 [1,2,12,10,6,11,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259734 : Forces 13 101 13 [1,2,0,10,6,11,8,7,12,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259735 : Forces 13 101 13 [1,2,0,10,6,11,8,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171876 : Forces 13 101 12 [1,2,0,10,6,11,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step259732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259734⟩, step259735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259736 : Forces 13 101 13 [1,2,0,10,6,0,8,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259737 : Forces 13 101 13 [1,2,12,10,6,0,8,7,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259738 : Forces 13 101 13 [1,2,0,10,6,12,8,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259739 : Forces 13 101 13 [1,2,0,10,6,0,8,7,11,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step171877 : Forces 13 101 12 [1,2,0,10,6,0,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step259736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259737⟩, True.intro⟩, True.intro⟩, step259738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171878 : Forces 13 101 12 [1,2,0,10,6,0,8,7,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106331 : Forces 13 101 11 [1,2,0,10,6,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171875⟩, True.intro⟩, True.intro⟩, step171876⟩, True.intro⟩, True.intro⟩, step171877⟩, step171878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171879 : Forces 13 101 12 [1,2,0,0,6,10,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step171880 : Forces 13 101 12 [1,2,11,0,6,10,8,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step259740 : Forces 13 101 13 [1,2,0,11,6,10,8,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259741 : Forces 13 101 13 [1,2,12,11,6,10,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259742 : Forces 13 101 13 [1,2,0,11,6,10,8,7,12,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259743 : Forces 13 101 13 [1,2,0,11,6,10,8,7,0,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171881 : Forces 13 101 12 [1,2,0,11,6,10,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step259740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259742⟩, step259743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171882 : Forces 13 101 12 [1,2,0,0,6,10,8,7,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171883 : Forces 13 101 12 [1,2,0,0,6,10,8,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106332 : Forces 13 101 11 [1,2,0,0,6,10,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step171879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171880⟩, step171881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171882⟩, step171883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171884 : Forces 13 101 12 [1,2,0,0,6,0,8,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step259744 : Forces 13 101 13 [1,2,11,0,6,0,8,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step259745 : Forces 13 101 13 [1,2,11,12,6,0,8,7,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step259746 : Forces 13 101 13 [1,2,11,0,6,12,8,7,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step259747 : Forces 13 101 13 [1,2,11,0,6,0,8,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171885 : Forces 13 101 12 [1,2,11,0,6,0,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step259744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step259745⟩, True.intro⟩, step259746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171886 : Forces 13 101 12 [1,2,0,11,6,0,8,7,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step171887 : Forces 13 101 12 [1,2,0,0,6,11,8,7,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step171888 : Forces 13 101 12 [1,2,0,0,6,0,8,7,10,11,5,4] [] Required := by
  refine priced 5001 [(128,p 0x992628f2c518828c2),(385,p 0x990628d2c518828c2),(128,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step106333 : Forces 13 101 11 [1,2,0,0,6,0,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step171884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171885⟩, step171886⟩, True.intro⟩, step171887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106334 : Forces 13 101 11 [1,2,0,0,6,0,8,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54972 : Forces 13 101 10 [1,2,0,0,6,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step106329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106330⟩, step106331⟩, True.intro⟩, step106332⟩, True.intro⟩, True.intro⟩, step106333⟩, step106334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24528 : Forces 13 101 9 [1,2,0,0,6,0,8,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54972
  decide +kernel

theorem step106335 : Forces 13 101 11 [1,2,0,0,6,0,0,7,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step106336 : Forces 13 101 11 [1,2,10,0,6,0,0,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step171889 : Forces 13 101 12 [1,2,0,10,6,0,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171890 : Forces 13 101 12 [1,2,11,10,6,0,0,7,8,0,5,4] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step259748 : Forces 13 101 13 [1,2,0,10,6,11,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259749 : Forces 13 101 13 [1,2,12,10,6,11,0,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259750 : Forces 13 101 13 [1,2,0,10,6,11,12,7,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259751 : Forces 13 101 13 [1,2,0,10,6,11,0,7,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171891 : Forces 13 101 12 [1,2,0,10,6,11,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259750⟩, True.intro⟩, True.intro⟩, step259751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259752 : Forces 13 101 13 [1,2,0,10,6,0,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259753 : Forces 13 101 13 [1,2,12,10,6,0,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259754 : Forces 13 101 13 [1,2,0,10,6,12,11,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259755 : Forces 13 101 13 [1,2,0,10,6,0,11,7,8,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step171892 : Forces 13 101 12 [1,2,0,10,6,0,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259753⟩, True.intro⟩, True.intro⟩, step259754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171893 : Forces 13 101 12 [1,2,0,10,6,0,0,7,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106337 : Forces 13 101 11 [1,2,0,10,6,0,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step171889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171890⟩, True.intro⟩, True.intro⟩, step171891⟩, step171892⟩, True.intro⟩, True.intro⟩, step171893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171894 : Forces 13 101 12 [1,2,0,0,6,10,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step171895 : Forces 13 101 12 [1,2,11,0,6,10,0,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step259756 : Forces 13 101 13 [1,2,0,11,6,10,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259757 : Forces 13 101 13 [1,2,12,11,6,10,0,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259758 : Forces 13 101 13 [1,2,0,11,6,10,12,7,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259759 : Forces 13 101 13 [1,2,0,11,6,10,0,7,8,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171896 : Forces 13 101 12 [1,2,0,11,6,10,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259758⟩, True.intro⟩, True.intro⟩, step259759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259760 : Forces 13 101 13 [1,2,0,0,6,10,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step259761 : Forces 13 101 13 [1,2,12,0,6,10,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259762 : Forces 13 101 13 [1,2,0,12,6,10,11,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259763 : Forces 13 101 13 [1,2,0,0,6,10,11,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171897 : Forces 13 101 12 [1,2,0,0,6,10,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259761⟩, step259762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171898 : Forces 13 101 12 [1,2,0,0,6,10,0,7,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106338 : Forces 13 101 11 [1,2,0,0,6,10,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step171894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171895⟩, step171896⟩, True.intro⟩, True.intro⟩, step171897⟩, True.intro⟩, True.intro⟩, step171898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171899 : Forces 13 101 12 [1,2,0,0,6,0,10,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step259764 : Forces 13 101 13 [1,2,11,0,6,0,10,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step259765 : Forces 13 101 13 [1,2,11,12,6,0,10,7,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step259766 : Forces 13 101 13 [1,2,11,0,6,12,10,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step259767 : Forces 13 101 13 [1,2,11,0,6,0,10,7,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step171900 : Forces 13 101 12 [1,2,11,0,6,0,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step259764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step259765⟩, True.intro⟩, step259766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171901 : Forces 13 101 12 [1,2,0,11,6,0,10,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step171902 : Forces 13 101 12 [1,2,0,0,6,11,10,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step171903 : Forces 13 101 12 [1,2,0,0,6,0,10,7,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106339 : Forces 13 101 11 [1,2,0,0,6,0,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step171899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171900⟩, step171901⟩, True.intro⟩, step171902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106340 : Forces 13 101 11 [1,2,0,0,6,0,0,7,8,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step54973 : Forces 13 101 10 [1,2,0,0,6,0,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step106335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106336⟩, step106337⟩, True.intro⟩, step106338⟩, step106339⟩, True.intro⟩, True.intro⟩, step106340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24529 : Forces 13 101 9 [1,2,0,0,6,0,0,7,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54973
  decide +kernel

theorem step106341 : Forces 13 101 11 [1,2,0,0,6,0,0,7,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step106342 : Forces 13 101 11 [1,2,10,0,6,0,0,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step171904 : Forces 13 101 12 [1,2,0,10,6,0,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step171905 : Forces 13 101 12 [1,2,11,10,6,0,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171906 : Forces 13 101 12 [1,2,0,10,6,11,0,7,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step259768 : Forces 13 101 13 [1,2,0,10,6,0,11,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259769 : Forces 13 101 13 [1,2,12,10,6,0,11,7,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step259770 : Forces 13 101 13 [1,2,0,10,6,12,11,7,0,8,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259771 : Forces 13 101 13 [1,2,0,10,6,0,11,7,12,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step171907 : Forces 13 101 12 [1,2,0,10,6,0,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step259768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259769⟩, True.intro⟩, True.intro⟩, step259770⟩, True.intro⟩, True.intro⟩, step259771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259772 : Forces 13 101 13 [1,2,0,10,6,0,0,7,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step259773 : Forces 13 101 13 [1,2,12,10,6,0,0,7,11,8,5,4] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step259774 : Forces 13 101 13 [1,2,0,10,6,12,0,7,11,8,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step259775 : Forces 13 101 13 [1,2,0,10,6,0,12,7,11,8,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step171908 : Forces 13 101 12 [1,2,0,10,6,0,0,7,11,8,5,4] [] Required := by
  refine splitGap ?_ step259772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259773⟩, True.intro⟩, True.intro⟩, step259774⟩, step259775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106343 : Forces 13 101 11 [1,2,0,10,6,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step171904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171905⟩, True.intro⟩, True.intro⟩, step171906⟩, step171907⟩, True.intro⟩, step171908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171909 : Forces 13 101 12 [1,2,0,0,6,10,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step171910 : Forces 13 101 12 [1,2,11,0,6,10,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171911 : Forces 13 101 12 [1,2,0,11,6,10,0,7,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step259776 : Forces 13 101 13 [1,2,0,0,6,10,11,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step259777 : Forces 13 101 13 [1,2,12,0,6,10,11,7,0,8,5,4] [] Required := by
  refine priced 5 [(1,p 0x5494a02908),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step259778 : Forces 13 101 13 [1,2,0,12,6,10,11,7,0,8,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259779 : Forces 13 101 13 [1,2,0,0,6,10,11,7,12,8,5,4] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step171912 : Forces 13 101 12 [1,2,0,0,6,10,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step259776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259777⟩, step259778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259780 : Forces 13 101 13 [1,2,0,0,6,10,0,7,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step259781 : Forces 13 101 13 [1,2,12,0,6,10,0,7,11,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step259782 : Forces 13 101 13 [1,2,0,12,6,10,0,7,11,8,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step259783 : Forces 13 101 13 [1,2,0,0,6,10,12,7,11,8,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step171913 : Forces 13 101 12 [1,2,0,0,6,10,0,7,11,8,5,4] [] Required := by
  refine splitGap ?_ step259780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259781⟩, step259782⟩, True.intro⟩, True.intro⟩, step259783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106344 : Forces 13 101 11 [1,2,0,0,6,10,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step171909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171910⟩, step171911⟩, True.intro⟩, True.intro⟩, step171912⟩, True.intro⟩, step171913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106345 : Forces 13 101 11 [1,2,0,0,6,0,10,7,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step106346 : Forces 13 101 11 [1,2,0,0,6,0,0,7,10,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54974 : Forces 13 101 10 [1,2,0,0,6,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step106341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106342⟩, step106343⟩, True.intro⟩, step106344⟩, step106345⟩, True.intro⟩, step106346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24530 : Forces 13 101 9 [1,2,0,0,6,0,0,7,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step54974
  decide +kernel

theorem step11050 : Forces 13 101 8 [1,2,0,0,6,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step24524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24525⟩, step24526⟩, True.intro⟩, step24527⟩, step24528⟩, True.intro⟩, step24529⟩, step24530⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
