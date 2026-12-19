import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27302 : Forces 13 101 9 [1,4,0,0,0,0,2,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step111468 : Forces 13 101 11 [1,4,8,0,0,0,2,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step111469 : Forces 13 101 11 [1,4,8,10,0,0,2,0,7,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step178886 : Forces 13 101 12 [1,4,8,0,10,0,2,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178887 : Forces 13 101 12 [1,4,8,11,10,0,2,0,7,0,6,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step178888 : Forces 13 101 12 [1,4,8,0,10,11,2,0,7,0,6,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step178889 : Forces 13 101 12 [1,4,8,0,10,0,2,11,7,0,6,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step178890 : Forces 13 101 12 [1,4,8,0,10,0,2,0,7,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111470 : Forces 13 101 11 [1,4,8,0,10,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step178886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178887⟩, True.intro⟩, step178888⟩, True.intro⟩, step178889⟩, True.intro⟩, step178890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111471 : Forces 13 101 11 [1,4,8,0,0,10,2,0,7,0,6,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111472 : Forces 13 101 11 [1,4,8,0,0,0,2,10,7,0,6,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step111473 : Forces 13 101 11 [1,4,8,0,0,0,2,0,7,10,6,3] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x44841c7962108)] ?_
  decide +kernel

theorem step59047 : Forces 13 101 10 [1,4,8,0,0,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step111468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111469⟩, step111470⟩, step111471⟩, True.intro⟩, step111472⟩, True.intro⟩, step111473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27303 : Forces 13 101 9 [1,4,8,0,0,0,2,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59047
  decide +kernel

theorem step111474 : Forces 13 101 11 [1,4,0,8,0,0,2,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111475 : Forces 13 101 11 [1,4,10,8,0,0,2,0,7,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step178891 : Forces 13 101 12 [1,4,0,8,10,0,2,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178892 : Forces 13 101 12 [1,4,11,8,10,0,2,0,7,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step266861 : Forces 13 101 13 [1,4,0,8,10,11,2,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266862 : Forces 13 101 13 [1,4,12,8,10,11,2,0,7,0,6,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step266863 : Forces 13 101 13 [1,4,0,8,10,11,2,12,7,0,6,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step266864 : Forces 13 101 13 [1,4,0,8,10,11,2,0,7,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step178893 : Forces 13 101 12 [1,4,0,8,10,11,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step266861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266863⟩, True.intro⟩, step266864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178894 : Forces 13 101 12 [1,4,0,8,10,0,2,11,7,0,6,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step178895 : Forces 13 101 12 [1,4,0,8,10,0,2,0,7,11,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step111476 : Forces 13 101 11 [1,4,0,8,10,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step178891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178892⟩, True.intro⟩, True.intro⟩, step178893⟩, True.intro⟩, step178894⟩, True.intro⟩, step178895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178896 : Forces 13 101 12 [1,4,0,8,0,10,2,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step178897 : Forces 13 101 12 [1,4,11,8,0,10,2,0,7,0,6,3] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step356565 : Forces 13 101 14 [1,4,0,8,11,10,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356566 : Forces 13 101 14 [1,4,13,8,11,10,2,0,7,0,6,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step356567 : Forces 13 101 14 [1,4,0,8,11,10,2,13,7,0,6,3] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step356568 : Forces 13 101 14 [1,4,0,8,11,10,2,0,7,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step266865 : Forces 13 101 13 [1,4,0,8,11,10,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356567⟩, True.intro⟩, step356568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178898 : Forces 13 101 12 [1,4,0,8,11,10,2,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step266865
  decide +kernel

theorem step407645 : Forces 13 101 15 [1,4,0,8,0,10,2,11,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407646 : Forces 13 101 15 [1,4,14,8,0,10,2,11,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step433683 : Forces 13 101 16 [1,4,0,8,14,10,2,11,7,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433684 : Forces 13 101 16 [1,4,15,8,14,10,2,11,7,0,6,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step433685 : Forces 13 101 16 [1,4,0,8,14,10,2,11,7,15,6,3] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step407647 : Forces 13 101 15 [1,4,0,8,14,10,2,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step433683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407648 : Forces 13 101 15 [1,4,0,8,0,10,2,11,7,14,6,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step356569 : Forces 13 101 14 [1,4,0,8,0,10,2,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step407645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407646⟩, True.intro⟩, step407647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266866 : Forces 13 101 13 [1,4,0,8,0,10,2,11,7,0,6,3] [] Required := by
  refine advance 6 8 ?_ step356569
  decide +kernel

theorem step178899 : Forces 13 101 12 [1,4,0,8,0,10,2,11,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step266866
  decide +kernel

theorem step356570 : Forces 13 101 14 [1,4,0,8,0,10,2,0,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356571 : Forces 13 101 14 [1,4,13,8,0,10,2,0,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step407649 : Forces 13 101 15 [1,4,0,8,13,10,2,0,7,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407650 : Forces 13 101 15 [1,4,14,8,13,10,2,0,7,11,6,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step407651 : Forces 13 101 15 [1,4,0,8,13,10,2,14,7,11,6,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step356572 : Forces 13 101 14 [1,4,0,8,13,10,2,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step407649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356573 : Forces 13 101 14 [1,4,0,8,0,10,2,13,7,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step266867 : Forces 13 101 13 [1,4,0,8,0,10,2,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step356570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356571⟩, True.intro⟩, step356572⟩, True.intro⟩, True.intro⟩, step356573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178900 : Forces 13 101 12 [1,4,0,8,0,10,2,0,7,11,6,3] [] Required := by
  refine advance 5 7 ?_ step266867
  decide +kernel

theorem step111477 : Forces 13 101 11 [1,4,0,8,0,10,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step178896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178897⟩, True.intro⟩, step178898⟩, True.intro⟩, True.intro⟩, step178899⟩, True.intro⟩, step178900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178901 : Forces 13 101 12 [1,4,0,8,0,0,2,10,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step178902 : Forces 13 101 12 [1,4,11,8,0,0,2,10,7,0,6,3] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step178903 : Forces 13 101 12 [1,4,0,8,11,0,2,10,7,0,6,3] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step407652 : Forces 13 101 15 [1,4,0,8,0,11,2,10,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407653 : Forces 13 101 15 [1,4,14,8,0,11,2,10,7,0,6,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step433686 : Forces 13 101 16 [1,4,0,8,14,11,2,10,7,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433687 : Forces 13 101 16 [1,4,15,8,14,11,2,10,7,0,6,3] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step433688 : Forces 13 101 16 [1,4,0,8,14,11,2,10,7,15,6,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step407654 : Forces 13 101 15 [1,4,0,8,14,11,2,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step433686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407655 : Forces 13 101 15 [1,4,0,8,0,11,2,10,7,14,6,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step356574 : Forces 13 101 14 [1,4,0,8,0,11,2,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step407652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407653⟩, True.intro⟩, step407654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266868 : Forces 13 101 13 [1,4,0,8,0,11,2,10,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step356574
  decide +kernel

theorem step178904 : Forces 13 101 12 [1,4,0,8,0,11,2,10,7,0,6,3] [] Required := by
  refine advance 6 8 ?_ step266868
  decide +kernel

theorem step178905 : Forces 13 101 12 [1,4,0,8,0,0,2,10,7,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step111478 : Forces 13 101 11 [1,4,0,8,0,0,2,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step178901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178902⟩, True.intro⟩, step178903⟩, step178904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178906 : Forces 13 101 12 [1,4,0,8,0,0,2,0,7,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step178907 : Forces 13 101 12 [1,4,11,8,0,0,2,0,7,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step178908 : Forces 13 101 12 [1,4,0,8,11,0,2,0,7,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step266869 : Forces 13 101 13 [1,4,0,8,0,11,2,0,7,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step266870 : Forces 13 101 13 [1,4,12,8,0,11,2,0,7,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266871 : Forces 13 101 13 [1,4,0,8,12,11,2,0,7,10,6,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step266872 : Forces 13 101 13 [1,4,0,8,0,11,2,12,7,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step178909 : Forces 13 101 12 [1,4,0,8,0,11,2,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step266869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266870⟩, True.intro⟩, step266871⟩, True.intro⟩, True.intro⟩, step266872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178910 : Forces 13 101 12 [1,4,0,8,0,0,2,11,7,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111479 : Forces 13 101 11 [1,4,0,8,0,0,2,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step178906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178907⟩, True.intro⟩, step178908⟩, step178909⟩, True.intro⟩, step178910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59048 : Forces 13 101 10 [1,4,0,8,0,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step111474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111475⟩, True.intro⟩, step111476⟩, step111477⟩, True.intro⟩, step111478⟩, True.intro⟩, step111479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27304 : Forces 13 101 9 [1,4,0,8,0,0,2,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59048
  decide +kernel

theorem step111480 : Forces 13 101 11 [1,4,0,0,8,0,2,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178911 : Forces 13 101 12 [1,4,10,0,8,0,2,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step266873 : Forces 13 101 13 [1,4,10,11,8,0,2,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266874 : Forces 13 101 13 [1,4,10,11,8,12,2,0,7,0,6,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step266875 : Forces 13 101 13 [1,4,10,11,8,0,2,12,7,0,6,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step266876 : Forces 13 101 13 [1,4,10,11,8,0,2,0,7,12,6,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step178912 : Forces 13 101 12 [1,4,10,11,8,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step266873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266874⟩, True.intro⟩, step266875⟩, True.intro⟩, step266876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266877 : Forces 13 101 13 [1,4,10,0,8,11,2,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step266878 : Forces 13 101 13 [1,4,10,12,8,11,2,0,7,0,6,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step266879 : Forces 13 101 13 [1,4,10,0,8,11,2,12,7,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step266880 : Forces 13 101 13 [1,4,10,0,8,11,2,0,7,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step178913 : Forces 13 101 12 [1,4,10,0,8,11,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step266877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266879⟩, True.intro⟩, step266880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266881 : Forces 13 101 13 [1,4,10,0,8,0,2,11,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step266882 : Forces 13 101 13 [1,4,10,12,8,0,2,11,7,0,6,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step266883 : Forces 13 101 13 [1,4,10,0,8,12,2,11,7,0,6,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step266884 : Forces 13 101 13 [1,4,10,0,8,0,2,11,7,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step178914 : Forces 13 101 12 [1,4,10,0,8,0,2,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step266881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266882⟩, True.intro⟩, step266883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178915 : Forces 13 101 12 [1,4,10,0,8,0,2,0,7,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111481 : Forces 13 101 11 [1,4,10,0,8,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step178911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178912⟩, True.intro⟩, step178913⟩, True.intro⟩, step178914⟩, True.intro⟩, step178915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178916 : Forces 13 101 12 [1,4,0,10,8,0,2,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266885 : Forces 13 101 13 [1,4,11,10,8,0,2,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266886 : Forces 13 101 13 [1,4,11,10,8,12,2,0,7,0,6,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step266887 : Forces 13 101 13 [1,4,11,10,8,0,2,12,7,0,6,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step266888 : Forces 13 101 13 [1,4,11,10,8,0,2,0,7,12,6,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step178917 : Forces 13 101 12 [1,4,11,10,8,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step266885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266886⟩, True.intro⟩, step266887⟩, True.intro⟩, step266888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266889 : Forces 13 101 13 [1,4,0,10,8,11,2,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266890 : Forces 13 101 13 [1,4,12,10,8,11,2,0,7,0,6,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step266891 : Forces 13 101 13 [1,4,0,10,8,11,2,12,7,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step266892 : Forces 13 101 13 [1,4,0,10,8,11,2,0,7,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step178918 : Forces 13 101 12 [1,4,0,10,8,11,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step266889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266891⟩, True.intro⟩, step266892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178919 : Forces 13 101 12 [1,4,0,10,8,0,2,11,7,0,6,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step178920 : Forces 13 101 12 [1,4,0,10,8,0,2,0,7,11,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step111482 : Forces 13 101 11 [1,4,0,10,8,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step178916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178917⟩, True.intro⟩, True.intro⟩, step178918⟩, True.intro⟩, step178919⟩, True.intro⟩, step178920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178921 : Forces 13 101 12 [1,4,0,0,8,10,2,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356575 : Forces 13 101 14 [1,4,11,0,8,10,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407656 : Forces 13 101 15 [1,4,11,13,8,10,2,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407657 : Forces 13 101 15 [1,4,11,13,8,10,2,14,7,0,6,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step407658 : Forces 13 101 15 [1,4,11,13,8,10,2,0,7,14,6,3] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step356576 : Forces 13 101 14 [1,4,11,13,8,10,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step407656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407657⟩, True.intro⟩, step407658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356577 : Forces 13 101 14 [1,4,11,0,8,10,2,13,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step356578 : Forces 13 101 14 [1,4,11,0,8,10,2,0,7,13,6,3] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step266893 : Forces 13 101 13 [1,4,11,0,8,10,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356577⟩, True.intro⟩, step356578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178922 : Forces 13 101 12 [1,4,11,0,8,10,2,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step266893
  decide +kernel

theorem step356579 : Forces 13 101 14 [1,4,0,11,8,10,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356580 : Forces 13 101 14 [1,4,13,11,8,10,2,0,7,0,6,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step356581 : Forces 13 101 14 [1,4,0,11,8,10,2,13,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step356582 : Forces 13 101 14 [1,4,0,11,8,10,2,0,7,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step266894 : Forces 13 101 13 [1,4,0,11,8,10,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356581⟩, True.intro⟩, step356582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178923 : Forces 13 101 12 [1,4,0,11,8,10,2,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step266894
  decide +kernel

theorem step178924 : Forces 13 101 12 [1,4,0,0,8,10,2,11,7,0,6,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step178925 : Forces 13 101 12 [1,4,0,0,8,10,2,0,7,11,6,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step111483 : Forces 13 101 11 [1,4,0,0,8,10,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step178921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178922⟩, step178923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178924⟩, True.intro⟩, step178925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178926 : Forces 13 101 12 [1,4,0,0,8,0,2,10,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step356583 : Forces 13 101 14 [1,4,11,0,8,0,2,10,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407659 : Forces 13 101 15 [1,4,11,13,8,0,2,10,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407660 : Forces 13 101 15 [1,4,11,13,8,14,2,10,7,0,6,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step407661 : Forces 13 101 15 [1,4,11,13,8,0,2,10,7,14,6,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step356584 : Forces 13 101 14 [1,4,11,13,8,0,2,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step407659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356585 : Forces 13 101 14 [1,4,11,0,8,13,2,10,7,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step356586 : Forces 13 101 14 [1,4,11,0,8,0,2,10,7,13,6,3] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step266895 : Forces 13 101 13 [1,4,11,0,8,0,2,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step356583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356584⟩, True.intro⟩, step356585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178927 : Forces 13 101 12 [1,4,11,0,8,0,2,10,7,0,6,3] [] Required := by
  refine advance 6 8 ?_ step266895
  decide +kernel

theorem step178928 : Forces 13 101 12 [1,4,0,11,8,0,2,10,7,0,6,3] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step178929 : Forces 13 101 12 [1,4,0,0,8,11,2,10,7,0,6,3] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step178930 : Forces 13 101 12 [1,4,0,0,8,0,2,10,7,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step111484 : Forces 13 101 11 [1,4,0,0,8,0,2,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step178926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178927⟩, step178928⟩, True.intro⟩, step178929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178931 : Forces 13 101 12 [1,4,0,0,8,0,2,0,7,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178932 : Forces 13 101 12 [1,4,11,0,8,0,2,0,7,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step178933 : Forces 13 101 12 [1,4,0,11,8,0,2,0,7,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178934 : Forces 13 101 12 [1,4,0,0,8,11,2,0,7,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step178935 : Forces 13 101 12 [1,4,0,0,8,0,2,11,7,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111485 : Forces 13 101 11 [1,4,0,0,8,0,2,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step178931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178932⟩, step178933⟩, True.intro⟩, step178934⟩, True.intro⟩, step178935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59049 : Forces 13 101 10 [1,4,0,0,8,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step111480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111481⟩, step111482⟩, True.intro⟩, step111483⟩, True.intro⟩, step111484⟩, True.intro⟩, step111485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27305 : Forces 13 101 9 [1,4,0,0,8,0,2,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59049
  decide +kernel

theorem step178936 : Forces 13 101 12 [1,4,0,0,0,8,2,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step266896 : Forces 13 101 13 [1,4,11,0,0,8,2,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step356587 : Forces 13 101 14 [1,4,11,12,0,8,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356588 : Forces 13 101 14 [1,4,11,12,13,8,2,0,7,0,6,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step356589 : Forces 13 101 14 [1,4,11,12,0,8,2,13,7,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step356590 : Forces 13 101 14 [1,4,11,12,0,8,2,0,7,13,6,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step266897 : Forces 13 101 13 [1,4,11,12,0,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356588⟩, True.intro⟩, True.intro⟩, step356589⟩, True.intro⟩, step356590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356591 : Forces 13 101 14 [1,4,11,0,12,8,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407662 : Forces 13 101 15 [1,4,11,13,12,8,2,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407663 : Forces 13 101 15 [1,4,11,13,12,8,2,14,7,0,6,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step407664 : Forces 13 101 15 [1,4,11,13,12,8,2,0,7,14,6,3] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step356592 : Forces 13 101 14 [1,4,11,13,12,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step407662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407663⟩, True.intro⟩, step407664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356593 : Forces 13 101 14 [1,4,11,0,12,8,2,13,7,0,6,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step356594 : Forces 13 101 14 [1,4,11,0,12,8,2,0,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step266898 : Forces 13 101 13 [1,4,11,0,12,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356593⟩, True.intro⟩, step356594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266899 : Forces 13 101 13 [1,4,11,0,0,8,2,12,7,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step266900 : Forces 13 101 13 [1,4,11,0,0,8,2,0,7,12,6,3] [] Required := by
  refine priced 10001 [(833,p 0x264a0e21061e68841842082102),(834,p 0x264a0e21061e58841842082102),(833,p 0x1121071e2108)] ?_
  decide +kernel

theorem step178937 : Forces 13 101 12 [1,4,11,0,0,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step266896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266897⟩, step266898⟩, True.intro⟩, True.intro⟩, step266899⟩, True.intro⟩, step266900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266901 : Forces 13 101 13 [1,4,0,11,0,8,2,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step356595 : Forces 13 101 14 [1,4,12,11,0,8,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356596 : Forces 13 101 14 [1,4,12,11,13,8,2,0,7,0,6,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step356597 : Forces 13 101 14 [1,4,12,11,0,8,2,13,7,0,6,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356598 : Forces 13 101 14 [1,4,12,11,0,8,2,0,7,13,6,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step266902 : Forces 13 101 13 [1,4,12,11,0,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356596⟩, True.intro⟩, True.intro⟩, step356597⟩, True.intro⟩, step356598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356599 : Forces 13 101 14 [1,4,0,11,12,8,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407665 : Forces 13 101 15 [1,4,13,11,12,8,2,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407666 : Forces 13 101 15 [1,4,13,11,12,8,2,14,7,0,6,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step407667 : Forces 13 101 15 [1,4,13,11,12,8,2,0,7,14,6,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step356600 : Forces 13 101 14 [1,4,13,11,12,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step407665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407666⟩, True.intro⟩, step407667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356601 : Forces 13 101 14 [1,4,0,11,12,8,2,13,7,0,6,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step356602 : Forces 13 101 14 [1,4,0,11,12,8,2,0,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step266903 : Forces 13 101 13 [1,4,0,11,12,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356601⟩, True.intro⟩, step356602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356603 : Forces 13 101 14 [1,4,0,11,0,8,2,12,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356604 : Forces 13 101 14 [1,4,13,11,0,8,2,12,7,0,6,3] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step356605 : Forces 13 101 14 [1,4,0,11,13,8,2,12,7,0,6,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step356606 : Forces 13 101 14 [1,4,0,11,0,8,2,12,7,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step266904 : Forces 13 101 13 [1,4,0,11,0,8,2,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step356603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356604⟩, True.intro⟩, step356605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356607 : Forces 13 101 14 [1,4,0,11,0,8,2,0,7,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356608 : Forces 13 101 14 [1,4,13,11,0,8,2,0,7,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step356609 : Forces 13 101 14 [1,4,0,11,13,8,2,0,7,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step356610 : Forces 13 101 14 [1,4,0,11,0,8,2,13,7,12,6,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step266905 : Forces 13 101 13 [1,4,0,11,0,8,2,0,7,12,6,3] [] Required := by
  refine splitGap ?_ step356607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356608⟩, True.intro⟩, step356609⟩, True.intro⟩, True.intro⟩, step356610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178938 : Forces 13 101 12 [1,4,0,11,0,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step266901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266902⟩, True.intro⟩, step266903⟩, True.intro⟩, True.intro⟩, step266904⟩, True.intro⟩, step266905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266906 : Forces 13 101 13 [1,4,0,0,11,8,2,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356611 : Forces 13 101 14 [1,4,12,0,11,8,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407668 : Forces 13 101 15 [1,4,12,13,11,8,2,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407669 : Forces 13 101 15 [1,4,12,13,11,8,2,14,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step407670 : Forces 13 101 15 [1,4,12,13,11,8,2,0,7,14,6,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step356612 : Forces 13 101 14 [1,4,12,13,11,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step407668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407669⟩, True.intro⟩, step407670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407671 : Forces 13 101 15 [1,4,12,0,11,8,2,13,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407672 : Forces 13 101 15 [1,4,12,14,11,8,2,13,7,0,6,3] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step407673 : Forces 13 101 15 [1,4,12,0,11,8,2,13,7,14,6,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step356613 : Forces 13 101 14 [1,4,12,0,11,8,2,13,7,0,6,3] [] Required := by
  refine splitGap ?_ step407671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356614 : Forces 13 101 14 [1,4,12,0,11,8,2,0,7,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step266907 : Forces 13 101 13 [1,4,12,0,11,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356613⟩, True.intro⟩, step356614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356615 : Forces 13 101 14 [1,4,0,12,11,8,2,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407674 : Forces 13 101 15 [1,4,13,12,11,8,2,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407675 : Forces 13 101 15 [1,4,13,12,11,8,2,14,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step407676 : Forces 13 101 15 [1,4,13,12,11,8,2,0,7,14,6,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step356616 : Forces 13 101 14 [1,4,13,12,11,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step407674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407675⟩, True.intro⟩, step407676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356617 : Forces 13 101 14 [1,4,0,12,11,8,2,13,7,0,6,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step356618 : Forces 13 101 14 [1,4,0,12,11,8,2,0,7,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step266908 : Forces 13 101 13 [1,4,0,12,11,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step356615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356617⟩, True.intro⟩, step356618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266909 : Forces 13 101 13 [1,4,0,0,11,8,2,12,7,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step266910 : Forces 13 101 13 [1,4,0,0,11,8,2,0,7,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step178939 : Forces 13 101 12 [1,4,0,0,11,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step266906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266907⟩, step266908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266909⟩, True.intro⟩, step266910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178940 : Forces 13 101 12 [1,4,0,0,0,8,2,11,7,0,6,3] [] Required := by
  refine priced 25 [(2,p 0xc98a48a520528e44f24418820c2),(1,p 0x325a923cb24418820c2),(1,p 0x3252923cb24318818c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step266911 : Forces 13 101 13 [1,4,0,0,0,8,2,0,7,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step266912 : Forces 13 101 13 [1,4,12,0,0,8,2,0,7,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step356619 : Forces 13 101 14 [1,4,0,12,0,8,2,0,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356620 : Forces 13 101 14 [1,4,13,12,0,8,2,0,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step407677 : Forces 13 101 15 [1,4,0,12,13,8,2,0,7,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407678 : Forces 13 101 15 [1,4,14,12,13,8,2,0,7,11,6,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step407679 : Forces 13 101 15 [1,4,0,12,13,8,2,14,7,11,6,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step356621 : Forces 13 101 14 [1,4,0,12,13,8,2,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step407677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356622 : Forces 13 101 14 [1,4,0,12,0,8,2,13,7,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step266913 : Forces 13 101 13 [1,4,0,12,0,8,2,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step356619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356620⟩, True.intro⟩, step356621⟩, True.intro⟩, True.intro⟩, step356622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266914 : Forces 13 101 13 [1,4,0,0,12,8,2,0,7,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step266915 : Forces 13 101 13 [1,4,0,0,0,8,2,12,7,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step178941 : Forces 13 101 12 [1,4,0,0,0,8,2,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step266911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266912⟩, step266913⟩, step266914⟩, True.intro⟩, True.intro⟩, step266915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111486 : Forces 13 101 11 [1,4,0,0,0,8,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step178936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178937⟩, step178938⟩, step178939⟩, True.intro⟩, True.intro⟩, step178940⟩, True.intro⟩, step178941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59050 : Forces 13 101 10 [1,4,0,0,0,8,2,0,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step111486
  decide +kernel

theorem step27306 : Forces 13 101 9 [1,4,0,0,0,8,2,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59050
  decide +kernel

theorem step27307 : Forces 13 101 9 [1,4,0,0,0,0,2,8,7,0,6,3] [] Required := by
  refine priced 10002 [(526,p 0x326292314818a3954d12c518828c2),(176,p 0x326292314818a39344f2c518828c2),(175,p 0x14a50f2cb24318818c2),(702,p 0x14a50f2cb1c318818c2),(175,p 0x14a50f2c91c318818c2),(351,p 0x1218c6)] ?_
  decide +kernel

theorem step27308 : Forces 13 101 9 [1,4,0,0,0,0,2,0,7,8,6,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12453 : Forces 13 101 8 [1,4,0,0,0,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step27302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27303⟩, step27304⟩, step27305⟩, step27306⟩, True.intro⟩, step27307⟩, True.intro⟩, step27308⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
