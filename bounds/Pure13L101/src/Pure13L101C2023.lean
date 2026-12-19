import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97053 : Forces 13 101 10 [3,1,0,0,0,0,0,6,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step97054 : Forces 13 101 10 [3,1,9,0,0,0,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482699e68a41852082902),(1177,p 0x192949226962108),(3529,p 0x1e6962108)] ?_
  decide +kernel

theorem step162624 : Forces 13 101 11 [3,1,0,9,0,0,0,6,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step162625 : Forces 13 101 11 [3,1,10,9,0,0,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step248828 : Forces 13 101 12 [3,1,0,9,10,0,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step248829 : Forces 13 101 12 [3,1,11,9,10,0,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step345863 : Forces 13 101 13 [3,1,0,9,10,11,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345864 : Forces 13 101 13 [3,1,12,9,10,11,0,6,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step402380 : Forces 13 101 14 [3,1,0,9,10,11,12,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402381 : Forces 13 101 14 [3,1,13,9,10,11,12,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402382 : Forces 13 101 14 [3,1,0,9,10,11,12,6,8,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step345865 : Forces 13 101 13 [3,1,0,9,10,11,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345866 : Forces 13 101 13 [3,1,0,9,10,11,0,6,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248830 : Forces 13 101 12 [3,1,0,9,10,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345865⟩, True.intro⟩, True.intro⟩, step345866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345867 : Forces 13 101 13 [3,1,0,9,10,0,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345868 : Forces 13 101 13 [3,1,12,9,10,0,11,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402383 : Forces 13 101 14 [3,1,0,9,10,12,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402384 : Forces 13 101 14 [3,1,13,9,10,12,11,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402385 : Forces 13 101 14 [3,1,0,9,10,12,11,6,8,13,5,2] [] Required := by
  refine priced 8 [(1,p 0x2c518820c2)] ?_
  decide +kernel

theorem step345869 : Forces 13 101 13 [3,1,0,9,10,12,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345870 : Forces 13 101 13 [3,1,0,9,10,0,11,6,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248831 : Forces 13 101 12 [3,1,0,9,10,0,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345868⟩, True.intro⟩, True.intro⟩, step345869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248832 : Forces 13 101 12 [3,1,0,9,10,0,0,6,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162626 : Forces 13 101 11 [3,1,0,9,10,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248829⟩, True.intro⟩, True.intro⟩, step248830⟩, step248831⟩, True.intro⟩, True.intro⟩, step248832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248833 : Forces 13 101 12 [3,1,0,9,0,10,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248834 : Forces 13 101 12 [3,1,11,9,0,10,0,6,8,0,5,2] [] Required := by
  refine priced 10001 [(909,p 0xc98a48c520992730f18a40a51852882942),(455,p 0xc94a49320e61a2948),(1363,p 0x739c294a)] ?_
  decide +kernel

theorem step345871 : Forces 13 101 13 [3,1,0,9,11,10,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345872 : Forces 13 101 13 [3,1,12,9,11,10,0,6,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step402386 : Forces 13 101 14 [3,1,0,9,11,10,12,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402387 : Forces 13 101 14 [3,1,13,9,11,10,12,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402388 : Forces 13 101 14 [3,1,0,9,11,10,12,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345873 : Forces 13 101 13 [3,1,0,9,11,10,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345874 : Forces 13 101 13 [3,1,0,9,11,10,0,6,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248835 : Forces 13 101 12 [3,1,0,9,11,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345873⟩, True.intro⟩, True.intro⟩, step345874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345875 : Forces 13 101 13 [3,1,0,9,0,10,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345876 : Forces 13 101 13 [3,1,12,9,0,10,11,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step345877 : Forces 13 101 13 [3,1,0,9,12,10,11,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345878 : Forces 13 101 13 [3,1,0,9,0,10,11,6,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248836 : Forces 13 101 12 [3,1,0,9,0,10,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345876⟩, True.intro⟩, step345877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248837 : Forces 13 101 12 [3,1,0,9,0,10,0,6,8,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162627 : Forces 13 101 11 [3,1,0,9,0,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248834⟩, True.intro⟩, step248835⟩, True.intro⟩, step248836⟩, True.intro⟩, True.intro⟩, step248837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248838 : Forces 13 101 12 [3,1,0,9,0,0,10,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248839 : Forces 13 101 12 [3,1,11,9,0,0,10,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step345879 : Forces 13 101 13 [3,1,0,9,11,0,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345880 : Forces 13 101 13 [3,1,12,9,11,0,10,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402389 : Forces 13 101 14 [3,1,0,9,11,12,10,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402390 : Forces 13 101 14 [3,1,13,9,11,12,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402391 : Forces 13 101 14 [3,1,0,9,11,12,10,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345881 : Forces 13 101 13 [3,1,0,9,11,12,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345882 : Forces 13 101 13 [3,1,0,9,11,0,10,6,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248840 : Forces 13 101 12 [3,1,0,9,11,0,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345880⟩, True.intro⟩, True.intro⟩, step345881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345883 : Forces 13 101 13 [3,1,0,9,0,11,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345884 : Forces 13 101 13 [3,1,12,9,0,11,10,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345885 : Forces 13 101 13 [3,1,0,9,12,11,10,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345886 : Forces 13 101 13 [3,1,0,9,0,11,10,6,8,12,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248841 : Forces 13 101 12 [3,1,0,9,0,11,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345884⟩, True.intro⟩, step345885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248842 : Forces 13 101 12 [3,1,0,9,0,0,10,6,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162628 : Forces 13 101 11 [3,1,0,9,0,0,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248839⟩, True.intro⟩, step248840⟩, step248841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162629 : Forces 13 101 11 [3,1,0,9,0,0,0,6,8,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step97055 : Forces 13 101 10 [3,1,0,9,0,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step162624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162625⟩, True.intro⟩, step162626⟩, step162627⟩, step162628⟩, True.intro⟩, True.intro⟩, step162629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162630 : Forces 13 101 11 [3,1,0,0,9,0,0,6,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step162631 : Forces 13 101 11 [3,1,10,0,9,0,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step248843 : Forces 13 101 12 [3,1,0,10,9,0,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step248844 : Forces 13 101 12 [3,1,11,10,9,0,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step345887 : Forces 13 101 13 [3,1,0,10,9,11,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444143 : Forces 13 101 16 [3,1,12,10,9,11,0,6,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444144 : Forces 13 101 16 [3,1,12,10,9,11,15,6,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step444145 : Forces 13 101 16 [3,1,12,10,9,11,0,6,8,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431368 : Forces 13 101 15 [3,1,12,10,9,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step444143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444144⟩, True.intro⟩, True.intro⟩, step444145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402392 : Forces 13 101 14 [3,1,12,10,9,11,0,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431368
  decide +kernel

theorem step345888 : Forces 13 101 13 [3,1,12,10,9,11,0,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402392
  decide +kernel

theorem step402393 : Forces 13 101 14 [3,1,0,10,9,11,12,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402394 : Forces 13 101 14 [3,1,13,10,9,11,12,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402395 : Forces 13 101 14 [3,1,0,10,9,11,12,6,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345889 : Forces 13 101 13 [3,1,0,10,9,11,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345890 : Forces 13 101 13 [3,1,0,10,9,11,0,6,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248845 : Forces 13 101 12 [3,1,0,10,9,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345889⟩, True.intro⟩, True.intro⟩, step345890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345891 : Forces 13 101 13 [3,1,0,10,9,0,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step444146 : Forces 13 101 16 [3,1,12,10,9,0,11,6,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444147 : Forces 13 101 16 [3,1,12,10,9,15,11,6,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step444148 : Forces 13 101 16 [3,1,12,10,9,0,11,6,8,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431369 : Forces 13 101 15 [3,1,12,10,9,0,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step444146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402396 : Forces 13 101 14 [3,1,12,10,9,0,11,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431369
  decide +kernel

theorem step345892 : Forces 13 101 13 [3,1,12,10,9,0,11,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402396
  decide +kernel

theorem step402397 : Forces 13 101 14 [3,1,0,10,9,12,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402398 : Forces 13 101 14 [3,1,13,10,9,12,11,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402399 : Forces 13 101 14 [3,1,0,10,9,12,11,6,8,13,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step345893 : Forces 13 101 13 [3,1,0,10,9,12,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345894 : Forces 13 101 13 [3,1,0,10,9,0,11,6,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248846 : Forces 13 101 12 [3,1,0,10,9,0,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345892⟩, True.intro⟩, True.intro⟩, step345893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248847 : Forces 13 101 12 [3,1,0,10,9,0,0,6,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162632 : Forces 13 101 11 [3,1,0,10,9,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248844⟩, True.intro⟩, True.intro⟩, step248845⟩, step248846⟩, True.intro⟩, True.intro⟩, step248847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248848 : Forces 13 101 12 [3,1,0,0,9,10,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step248849 : Forces 13 101 12 [3,1,11,0,9,10,0,6,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step345895 : Forces 13 101 13 [3,1,0,11,9,10,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444149 : Forces 13 101 16 [3,1,12,11,9,10,0,6,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step450489 : Forces 13 101 18 [3,1,12,11,9,10,15,6,8,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450490 : Forces 13 101 18 [3,1,12,11,9,10,15,6,8,17,5,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step449109 : Forces 13 101 17 [3,1,12,11,9,10,15,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step450489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444150 : Forces 13 101 16 [3,1,12,11,9,10,15,6,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step449109
  decide +kernel

theorem step444151 : Forces 13 101 16 [3,1,12,11,9,10,0,6,8,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step431370 : Forces 13 101 15 [3,1,12,11,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step444149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444150⟩, True.intro⟩, True.intro⟩, step444151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402400 : Forces 13 101 14 [3,1,12,11,9,10,0,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431370
  decide +kernel

theorem step345896 : Forces 13 101 13 [3,1,12,11,9,10,0,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402400
  decide +kernel

theorem step402401 : Forces 13 101 14 [3,1,0,11,9,10,12,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402402 : Forces 13 101 14 [3,1,13,11,9,10,12,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402403 : Forces 13 101 14 [3,1,0,11,9,10,12,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345897 : Forces 13 101 13 [3,1,0,11,9,10,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345898 : Forces 13 101 13 [3,1,0,11,9,10,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248850 : Forces 13 101 12 [3,1,0,11,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345897⟩, True.intro⟩, True.intro⟩, step345898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345899 : Forces 13 101 13 [3,1,0,0,9,10,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444152 : Forces 13 101 16 [3,1,12,0,9,10,11,6,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444153 : Forces 13 101 16 [3,1,12,15,9,10,11,6,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step444154 : Forces 13 101 16 [3,1,12,0,9,10,11,6,8,15,5,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step431371 : Forces 13 101 15 [3,1,12,0,9,10,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step444152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402404 : Forces 13 101 14 [3,1,12,0,9,10,11,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431371
  decide +kernel

theorem step345900 : Forces 13 101 13 [3,1,12,0,9,10,11,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402404
  decide +kernel

theorem step345901 : Forces 13 101 13 [3,1,0,12,9,10,11,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345902 : Forces 13 101 13 [3,1,0,0,9,10,11,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248851 : Forces 13 101 12 [3,1,0,0,9,10,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345900⟩, step345901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248852 : Forces 13 101 12 [3,1,0,0,9,10,0,6,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step162633 : Forces 13 101 11 [3,1,0,0,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248849⟩, step248850⟩, True.intro⟩, True.intro⟩, step248851⟩, True.intro⟩, True.intro⟩, step248852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248853 : Forces 13 101 12 [3,1,0,0,9,0,10,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248854 : Forces 13 101 12 [3,1,11,0,9,0,10,6,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step345903 : Forces 13 101 13 [3,1,0,11,9,0,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345904 : Forces 13 101 13 [3,1,12,11,9,0,10,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step402405 : Forces 13 101 14 [3,1,0,11,9,12,10,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402406 : Forces 13 101 14 [3,1,13,11,9,12,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402407 : Forces 13 101 14 [3,1,0,11,9,12,10,6,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345905 : Forces 13 101 13 [3,1,0,11,9,12,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345906 : Forces 13 101 13 [3,1,0,11,9,0,10,6,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248855 : Forces 13 101 12 [3,1,0,11,9,0,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345904⟩, True.intro⟩, True.intro⟩, step345905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345907 : Forces 13 101 13 [3,1,0,0,9,11,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345908 : Forces 13 101 13 [3,1,12,0,9,11,10,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345909 : Forces 13 101 13 [3,1,0,12,9,11,10,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345910 : Forces 13 101 13 [3,1,0,0,9,11,10,6,8,12,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step248856 : Forces 13 101 12 [3,1,0,0,9,11,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345908⟩, step345909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248857 : Forces 13 101 12 [3,1,0,0,9,0,10,6,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162634 : Forces 13 101 11 [3,1,0,0,9,0,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248854⟩, step248855⟩, True.intro⟩, step248856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162635 : Forces 13 101 11 [3,1,0,0,9,0,0,6,8,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97056 : Forces 13 101 10 [3,1,0,0,9,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step162630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162631⟩, step162632⟩, True.intro⟩, step162633⟩, step162634⟩, True.intro⟩, True.intro⟩, step162635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162636 : Forces 13 101 11 [3,1,0,0,0,9,0,6,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162637 : Forces 13 101 11 [3,1,10,0,0,9,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step248858 : Forces 13 101 12 [3,1,0,10,0,9,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248859 : Forces 13 101 12 [3,1,11,10,0,9,0,6,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step345911 : Forces 13 101 13 [3,1,0,10,11,9,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444155 : Forces 13 101 16 [3,1,12,10,11,9,0,6,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444156 : Forces 13 101 16 [3,1,12,10,11,9,15,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step444157 : Forces 13 101 16 [3,1,12,10,11,9,0,6,8,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431372 : Forces 13 101 15 [3,1,12,10,11,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step444155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444156⟩, True.intro⟩, True.intro⟩, step444157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402408 : Forces 13 101 14 [3,1,12,10,11,9,0,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431372
  decide +kernel

theorem step345912 : Forces 13 101 13 [3,1,12,10,11,9,0,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402408
  decide +kernel

theorem step345913 : Forces 13 101 13 [3,1,0,10,11,9,12,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345914 : Forces 13 101 13 [3,1,0,10,11,9,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step248860 : Forces 13 101 12 [3,1,0,10,11,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345913⟩, True.intro⟩, True.intro⟩, step345914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345915 : Forces 13 101 13 [3,1,0,10,0,9,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345916 : Forces 13 101 13 [3,1,12,10,0,9,11,6,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step402409 : Forces 13 101 14 [3,1,0,10,12,9,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402410 : Forces 13 101 14 [3,1,13,10,12,9,11,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402411 : Forces 13 101 14 [3,1,0,10,12,9,11,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step345917 : Forces 13 101 13 [3,1,0,10,12,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345918 : Forces 13 101 13 [3,1,0,10,0,9,11,6,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248861 : Forces 13 101 12 [3,1,0,10,0,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345916⟩, True.intro⟩, step345917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248862 : Forces 13 101 12 [3,1,0,10,0,9,0,6,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162638 : Forces 13 101 11 [3,1,0,10,0,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248859⟩, True.intro⟩, step248860⟩, True.intro⟩, step248861⟩, True.intro⟩, True.intro⟩, step248862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248863 : Forces 13 101 12 [3,1,0,0,10,9,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step248864 : Forces 13 101 12 [3,1,11,0,10,9,0,6,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step345919 : Forces 13 101 13 [3,1,0,11,10,9,0,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444158 : Forces 13 101 16 [3,1,12,11,10,9,0,6,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444159 : Forces 13 101 16 [3,1,12,11,10,9,15,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step444160 : Forces 13 101 16 [3,1,12,11,10,9,0,6,8,15,5,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step431373 : Forces 13 101 15 [3,1,12,11,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step444158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444159⟩, True.intro⟩, True.intro⟩, step444160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402412 : Forces 13 101 14 [3,1,12,11,10,9,0,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431373
  decide +kernel

theorem step345920 : Forces 13 101 13 [3,1,12,11,10,9,0,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402412
  decide +kernel

theorem step345921 : Forces 13 101 13 [3,1,0,11,10,9,12,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345922 : Forces 13 101 13 [3,1,0,11,10,9,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248865 : Forces 13 101 12 [3,1,0,11,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345921⟩, True.intro⟩, True.intro⟩, step345922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345923 : Forces 13 101 13 [3,1,0,0,10,9,11,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444161 : Forces 13 101 16 [3,1,12,0,10,9,11,6,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444162 : Forces 13 101 16 [3,1,12,15,10,9,11,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step444163 : Forces 13 101 16 [3,1,12,0,10,9,11,6,8,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step431374 : Forces 13 101 15 [3,1,12,0,10,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step444161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402413 : Forces 13 101 14 [3,1,12,0,10,9,11,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step431374
  decide +kernel

theorem step345924 : Forces 13 101 13 [3,1,12,0,10,9,11,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402413
  decide +kernel

theorem step402414 : Forces 13 101 14 [3,1,0,12,10,9,11,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402415 : Forces 13 101 14 [3,1,13,12,10,9,11,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402416 : Forces 13 101 14 [3,1,0,12,10,9,11,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step345925 : Forces 13 101 13 [3,1,0,12,10,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345926 : Forces 13 101 13 [3,1,0,0,10,9,11,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248866 : Forces 13 101 12 [3,1,0,0,10,9,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345924⟩, step345925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248867 : Forces 13 101 12 [3,1,0,0,10,9,0,6,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step162639 : Forces 13 101 11 [3,1,0,0,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248864⟩, step248865⟩, True.intro⟩, True.intro⟩, step248866⟩, True.intro⟩, True.intro⟩, step248867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248868 : Forces 13 101 12 [3,1,0,0,0,9,10,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248869 : Forces 13 101 12 [3,1,11,0,0,9,10,6,8,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32629229481e58841842082102),(1,p 0x294a1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step345927 : Forces 13 101 13 [3,1,0,11,0,9,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345928 : Forces 13 101 13 [3,1,12,11,0,9,10,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step402417 : Forces 13 101 14 [3,1,0,11,12,9,10,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402418 : Forces 13 101 14 [3,1,13,11,12,9,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402419 : Forces 13 101 14 [3,1,0,11,12,9,10,6,8,13,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step345929 : Forces 13 101 13 [3,1,0,11,12,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345930 : Forces 13 101 13 [3,1,0,11,0,9,10,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248870 : Forces 13 101 12 [3,1,0,11,0,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345928⟩, True.intro⟩, step345929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345931 : Forces 13 101 13 [3,1,0,0,11,9,10,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345932 : Forces 13 101 13 [3,1,12,0,11,9,10,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402420 : Forces 13 101 14 [3,1,0,12,11,9,10,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402421 : Forces 13 101 14 [3,1,13,12,11,9,10,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402422 : Forces 13 101 14 [3,1,0,12,11,9,10,6,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345933 : Forces 13 101 13 [3,1,0,12,11,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345934 : Forces 13 101 13 [3,1,0,0,11,9,10,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248871 : Forces 13 101 12 [3,1,0,0,11,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345932⟩, step345933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248872 : Forces 13 101 12 [3,1,0,0,0,9,10,6,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162640 : Forces 13 101 11 [3,1,0,0,0,9,10,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248869⟩, step248870⟩, step248871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162641 : Forces 13 101 11 [3,1,0,0,0,9,0,6,8,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97057 : Forces 13 101 10 [3,1,0,0,0,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step162636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162637⟩, step162638⟩, step162639⟩, True.intro⟩, step162640⟩, True.intro⟩, True.intro⟩, step162641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162642 : Forces 13 101 11 [3,1,0,0,0,0,9,6,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step162643 : Forces 13 101 11 [3,1,10,0,0,0,9,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step248873 : Forces 13 101 12 [3,1,0,10,0,0,9,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248874 : Forces 13 101 12 [3,1,11,10,0,0,9,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345935 : Forces 13 101 13 [3,1,0,10,11,0,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345936 : Forces 13 101 13 [3,1,12,10,11,0,9,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step345937 : Forces 13 101 13 [3,1,0,10,11,12,9,6,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step345938 : Forces 13 101 13 [3,1,0,10,11,0,9,6,8,12,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step248875 : Forces 13 101 12 [3,1,0,10,11,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345936⟩, True.intro⟩, True.intro⟩, step345937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345939 : Forces 13 101 13 [3,1,0,10,0,11,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345940 : Forces 13 101 13 [3,1,12,10,0,11,9,6,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step345941 : Forces 13 101 13 [3,1,0,10,12,11,9,6,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step345942 : Forces 13 101 13 [3,1,0,10,0,11,9,6,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step248876 : Forces 13 101 12 [3,1,0,10,0,11,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345940⟩, True.intro⟩, step345941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248877 : Forces 13 101 12 [3,1,0,10,0,0,9,6,8,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162644 : Forces 13 101 11 [3,1,0,10,0,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248874⟩, True.intro⟩, step248875⟩, step248876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248878 : Forces 13 101 12 [3,1,0,0,10,0,9,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248879 : Forces 13 101 12 [3,1,11,0,10,0,9,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345943 : Forces 13 101 13 [3,1,0,11,10,0,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345944 : Forces 13 101 13 [3,1,12,11,10,0,9,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step345945 : Forces 13 101 13 [3,1,0,11,10,12,9,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step345946 : Forces 13 101 13 [3,1,0,11,10,0,9,6,8,12,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step248880 : Forces 13 101 12 [3,1,0,11,10,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345944⟩, True.intro⟩, True.intro⟩, step345945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345947 : Forces 13 101 13 [3,1,0,0,10,11,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345948 : Forces 13 101 13 [3,1,12,0,10,11,9,6,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step402423 : Forces 13 101 14 [3,1,0,12,10,11,9,6,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402424 : Forces 13 101 14 [3,1,13,12,10,11,9,6,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step402425 : Forces 13 101 14 [3,1,0,12,10,11,9,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step345949 : Forces 13 101 13 [3,1,0,12,10,11,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step402423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345950 : Forces 13 101 13 [3,1,0,0,10,11,9,6,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step248881 : Forces 13 101 12 [3,1,0,0,10,11,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345948⟩, step345949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248882 : Forces 13 101 12 [3,1,0,0,10,0,9,6,8,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162645 : Forces 13 101 11 [3,1,0,0,10,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248879⟩, step248880⟩, True.intro⟩, step248881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248883 : Forces 13 101 12 [3,1,0,0,0,10,9,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248884 : Forces 13 101 12 [3,1,11,0,0,10,9,6,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345951 : Forces 13 101 13 [3,1,0,11,0,10,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345952 : Forces 13 101 13 [3,1,12,11,0,10,9,6,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step345953 : Forces 13 101 13 [3,1,0,11,12,10,9,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step345954 : Forces 13 101 13 [3,1,0,11,0,10,9,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248885 : Forces 13 101 12 [3,1,0,11,0,10,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345952⟩, True.intro⟩, step345953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345955 : Forces 13 101 13 [3,1,0,0,11,10,9,6,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345956 : Forces 13 101 13 [3,1,12,0,11,10,9,6,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step345957 : Forces 13 101 13 [3,1,0,12,11,10,9,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step345958 : Forces 13 101 13 [3,1,0,0,11,10,9,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248886 : Forces 13 101 12 [3,1,0,0,11,10,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step345955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345956⟩, step345957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248887 : Forces 13 101 12 [3,1,0,0,0,10,9,6,8,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162646 : Forces 13 101 11 [3,1,0,0,0,10,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step248883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248884⟩, step248885⟩, step248886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162647 : Forces 13 101 11 [3,1,0,0,0,0,9,6,8,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step97058 : Forces 13 101 10 [3,1,0,0,0,0,9,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step162642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162643⟩, step162644⟩, step162645⟩, step162646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97059 : Forces 13 101 10 [3,1,0,0,0,0,0,6,8,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step47229 : Forces 13 101 9 [3,1,0,0,0,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step97053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97054⟩, step97055⟩, step97056⟩, step97057⟩, step97058⟩, True.intro⟩, True.intro⟩, step97059⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
