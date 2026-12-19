import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97067 : Forces 13 101 10 [3,1,0,8,0,0,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step97068 : Forces 13 101 10 [3,1,9,8,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step162666 : Forces 13 101 11 [3,1,0,8,9,0,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step162667 : Forces 13 101 11 [3,1,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step248933 : Forces 13 101 12 [3,1,0,8,9,10,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step248934 : Forces 13 101 12 [3,1,11,8,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step346031 : Forces 13 101 13 [3,1,0,8,9,10,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346032 : Forces 13 101 13 [3,1,12,8,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step402438 : Forces 13 101 14 [3,1,0,8,9,10,11,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402439 : Forces 13 101 14 [3,1,13,8,9,10,11,12,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step402440 : Forces 13 101 14 [3,1,0,8,9,10,11,12,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step346033 : Forces 13 101 13 [3,1,0,8,9,10,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step402438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346034 : Forces 13 101 13 [3,1,0,8,9,10,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248935 : Forces 13 101 12 [3,1,0,8,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346033⟩, True.intro⟩, step346034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248936 : Forces 13 101 12 [3,1,0,8,9,10,0,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step248937 : Forces 13 101 12 [3,1,0,8,9,10,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step162668 : Forces 13 101 11 [3,1,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step248933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248935⟩, step248936⟩, True.intro⟩, step248937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248938 : Forces 13 101 12 [3,1,0,8,9,0,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248939 : Forces 13 101 12 [3,1,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step346035 : Forces 13 101 13 [3,1,0,8,9,11,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346036 : Forces 13 101 13 [3,1,12,8,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step346037 : Forces 13 101 13 [3,1,0,8,9,11,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step346038 : Forces 13 101 13 [3,1,0,8,9,11,10,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248940 : Forces 13 101 12 [3,1,0,8,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346037⟩, True.intro⟩, step346038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248941 : Forces 13 101 12 [3,1,0,8,9,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step248942 : Forces 13 101 12 [3,1,0,8,9,0,10,0,6,11,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step162669 : Forces 13 101 11 [3,1,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step248938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248939⟩, True.intro⟩, True.intro⟩, step248940⟩, True.intro⟩, step248941⟩, True.intro⟩, step248942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248943 : Forces 13 101 12 [3,1,0,8,9,0,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step248944 : Forces 13 101 12 [3,1,11,8,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step346039 : Forces 13 101 13 [3,1,0,8,9,11,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346040 : Forces 13 101 13 [3,1,12,8,9,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346041 : Forces 13 101 13 [3,1,0,8,9,11,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step346042 : Forces 13 101 13 [3,1,0,8,9,11,0,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248945 : Forces 13 101 12 [3,1,0,8,9,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346041⟩, True.intro⟩, True.intro⟩, step346042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346043 : Forces 13 101 13 [3,1,0,8,9,0,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346044 : Forces 13 101 13 [3,1,12,8,9,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346045 : Forces 13 101 13 [3,1,0,8,9,12,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step346046 : Forces 13 101 13 [3,1,0,8,9,0,11,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248946 : Forces 13 101 12 [3,1,0,8,9,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346044⟩, True.intro⟩, True.intro⟩, step346045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248947 : Forces 13 101 12 [3,1,0,8,9,0,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162670 : Forces 13 101 11 [3,1,0,8,9,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step248943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248944⟩, True.intro⟩, True.intro⟩, step248945⟩, step248946⟩, True.intro⟩, True.intro⟩, step248947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162671 : Forces 13 101 11 [3,1,0,8,9,0,0,0,6,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step97069 : Forces 13 101 10 [3,1,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162667⟩, True.intro⟩, True.intro⟩, step162668⟩, step162669⟩, step162670⟩, True.intro⟩, step162671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162672 : Forces 13 101 11 [3,1,0,8,0,9,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162673 : Forces 13 101 11 [3,1,10,8,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1931492a990730f18a40a51852882942),(1,p 0x3252924d11ce61a2948),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step248948 : Forces 13 101 12 [3,1,0,8,10,9,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step248949 : Forces 13 101 12 [3,1,11,8,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step346047 : Forces 13 101 13 [3,1,0,8,10,9,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346048 : Forces 13 101 13 [3,1,12,8,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step346049 : Forces 13 101 13 [3,1,0,8,10,9,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step346050 : Forces 13 101 13 [3,1,0,8,10,9,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248950 : Forces 13 101 12 [3,1,0,8,10,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346049⟩, True.intro⟩, step346050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346051 : Forces 13 101 13 [3,1,0,8,10,9,0,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346052 : Forces 13 101 13 [3,1,12,8,10,9,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step402441 : Forces 13 101 14 [3,1,0,8,10,9,12,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402442 : Forces 13 101 14 [3,1,13,8,10,9,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402443 : Forces 13 101 14 [3,1,0,8,10,9,12,11,6,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step346053 : Forces 13 101 13 [3,1,0,8,10,9,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step402441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346054 : Forces 13 101 13 [3,1,0,8,10,9,0,11,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248951 : Forces 13 101 12 [3,1,0,8,10,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346053⟩, True.intro⟩, True.intro⟩, step346054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248952 : Forces 13 101 12 [3,1,0,8,10,9,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162674 : Forces 13 101 11 [3,1,0,8,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step248948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248950⟩, step248951⟩, True.intro⟩, step248952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248953 : Forces 13 101 12 [3,1,0,8,0,9,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step248954 : Forces 13 101 12 [3,1,11,8,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step248955 : Forces 13 101 12 [3,1,0,8,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step346055 : Forces 13 101 13 [3,1,0,8,0,9,10,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346056 : Forces 13 101 13 [3,1,12,8,0,9,10,11,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step346057 : Forces 13 101 13 [3,1,0,8,12,9,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step346058 : Forces 13 101 13 [3,1,0,8,0,9,10,11,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248956 : Forces 13 101 12 [3,1,0,8,0,9,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346056⟩, True.intro⟩, step346057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346059 : Forces 13 101 13 [3,1,0,8,0,9,10,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step346060 : Forces 13 101 13 [3,1,12,8,0,9,10,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402444 : Forces 13 101 14 [3,1,0,8,12,9,10,0,6,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step402445 : Forces 13 101 14 [3,1,13,8,12,9,10,0,6,11,5,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step402446 : Forces 13 101 14 [3,1,0,8,12,9,10,13,6,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step346061 : Forces 13 101 13 [3,1,0,8,12,9,10,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step402444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346062 : Forces 13 101 13 [3,1,0,8,0,9,10,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248957 : Forces 13 101 12 [3,1,0,8,0,9,10,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step346059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346060⟩, True.intro⟩, step346061⟩, True.intro⟩, True.intro⟩, step346062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162675 : Forces 13 101 11 [3,1,0,8,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step248953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248954⟩, True.intro⟩, step248955⟩, True.intro⟩, True.intro⟩, step248956⟩, True.intro⟩, step248957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248958 : Forces 13 101 12 [3,1,0,8,0,9,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step402447 : Forces 13 101 14 [3,1,11,8,0,9,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step402448 : Forces 13 101 14 [3,1,11,8,13,9,0,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452904c839839ca)] ?_
  decide +kernel

theorem step402449 : Forces 13 101 14 [3,1,11,8,0,9,13,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step402450 : Forces 13 101 14 [3,1,11,8,0,9,0,10,6,13,5,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step346063 : Forces 13 101 13 [3,1,11,8,0,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402448⟩, True.intro⟩, step402449⟩, True.intro⟩, True.intro⟩, step402450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248959 : Forces 13 101 12 [3,1,11,8,0,9,0,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346063
  decide +kernel

theorem step346064 : Forces 13 101 13 [3,1,0,8,11,9,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346065 : Forces 13 101 13 [3,1,12,8,11,9,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346066 : Forces 13 101 13 [3,1,0,8,11,9,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step346067 : Forces 13 101 13 [3,1,0,8,11,9,0,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248960 : Forces 13 101 12 [3,1,0,8,11,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346066⟩, True.intro⟩, True.intro⟩, step346067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346068 : Forces 13 101 13 [3,1,0,8,0,9,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346069 : Forces 13 101 13 [3,1,12,8,0,9,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346070 : Forces 13 101 13 [3,1,0,8,12,9,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step346071 : Forces 13 101 13 [3,1,0,8,0,9,11,10,6,12,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x1e314824418820c2),(556,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step248961 : Forces 13 101 12 [3,1,0,8,0,9,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346069⟩, True.intro⟩, step346070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248962 : Forces 13 101 12 [3,1,0,8,0,9,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162676 : Forces 13 101 11 [3,1,0,8,0,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step248958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248959⟩, True.intro⟩, step248960⟩, True.intro⟩, step248961⟩, True.intro⟩, True.intro⟩, step248962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162677 : Forces 13 101 11 [3,1,0,8,0,9,0,0,6,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x65320e61e314824418820c2),(1111,p 0x5531ce61e314824418820c2),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step97070 : Forces 13 101 10 [3,1,0,8,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162673⟩, True.intro⟩, step162674⟩, True.intro⟩, step162675⟩, step162676⟩, True.intro⟩, step162677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162678 : Forces 13 101 11 [3,1,0,8,0,0,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162679 : Forces 13 101 11 [3,1,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step248963 : Forces 13 101 12 [3,1,0,8,10,0,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248964 : Forces 13 101 12 [3,1,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step346072 : Forces 13 101 13 [3,1,0,8,10,11,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346073 : Forces 13 101 13 [3,1,12,8,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step346074 : Forces 13 101 13 [3,1,0,8,10,11,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step346075 : Forces 13 101 13 [3,1,0,8,10,11,9,0,6,12,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step248965 : Forces 13 101 12 [3,1,0,8,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346074⟩, True.intro⟩, step346075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346076 : Forces 13 101 13 [3,1,0,8,10,0,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346077 : Forces 13 101 13 [3,1,12,8,10,0,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step402451 : Forces 13 101 14 [3,1,0,8,10,12,9,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402452 : Forces 13 101 14 [3,1,13,8,10,12,9,11,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402453 : Forces 13 101 14 [3,1,0,8,10,12,9,11,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step346078 : Forces 13 101 13 [3,1,0,8,10,12,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step402451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346079 : Forces 13 101 13 [3,1,0,8,10,0,9,11,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248966 : Forces 13 101 12 [3,1,0,8,10,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346077⟩, True.intro⟩, True.intro⟩, step346078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248967 : Forces 13 101 12 [3,1,0,8,10,0,9,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162680 : Forces 13 101 11 [3,1,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step248963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248964⟩, True.intro⟩, True.intro⟩, step248965⟩, True.intro⟩, step248966⟩, True.intro⟩, step248967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248968 : Forces 13 101 12 [3,1,0,8,0,10,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step248969 : Forces 13 101 12 [3,1,11,8,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step248970 : Forces 13 101 12 [3,1,0,8,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step346080 : Forces 13 101 13 [3,1,0,8,0,10,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346081 : Forces 13 101 13 [3,1,12,8,0,10,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step346082 : Forces 13 101 13 [3,1,0,8,12,10,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step346083 : Forces 13 101 13 [3,1,0,8,0,10,9,11,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248971 : Forces 13 101 12 [3,1,0,8,0,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346081⟩, True.intro⟩, step346082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346084 : Forces 13 101 13 [3,1,0,8,0,10,9,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step346085 : Forces 13 101 13 [3,1,12,8,0,10,9,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step346086 : Forces 13 101 13 [3,1,0,8,12,10,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step346087 : Forces 13 101 13 [3,1,0,8,0,10,9,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248972 : Forces 13 101 12 [3,1,0,8,0,10,9,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step346084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346085⟩, True.intro⟩, step346086⟩, True.intro⟩, True.intro⟩, step346087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162681 : Forces 13 101 11 [3,1,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step248968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248969⟩, True.intro⟩, step248970⟩, True.intro⟩, True.intro⟩, step248971⟩, True.intro⟩, step248972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248973 : Forces 13 101 12 [3,1,0,8,0,0,9,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248974 : Forces 13 101 12 [3,1,11,8,0,0,9,10,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step248975 : Forces 13 101 12 [3,1,0,8,11,0,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step346088 : Forces 13 101 13 [3,1,0,8,0,11,9,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346089 : Forces 13 101 13 [3,1,12,8,0,11,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346090 : Forces 13 101 13 [3,1,0,8,12,11,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step346091 : Forces 13 101 13 [3,1,0,8,0,11,9,10,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step248976 : Forces 13 101 12 [3,1,0,8,0,11,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346089⟩, True.intro⟩, step346090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248977 : Forces 13 101 12 [3,1,0,8,0,0,9,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162682 : Forces 13 101 11 [3,1,0,8,0,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step248973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248974⟩, True.intro⟩, step248975⟩, step248976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162683 : Forces 13 101 11 [3,1,0,8,0,0,9,0,6,10,5,2] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step97071 : Forces 13 101 10 [3,1,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162679⟩, True.intro⟩, step162680⟩, step162681⟩, True.intro⟩, step162682⟩, True.intro⟩, step162683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162684 : Forces 13 101 11 [3,1,0,8,0,0,0,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step162685 : Forces 13 101 11 [3,1,10,8,0,0,0,9,6,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a41344d18a40a51852882942),(1818,p 0xa52889a294a),(1818,p 0x79a294a),(1819,p 0x318c)] ?_
  decide +kernel

theorem step248978 : Forces 13 101 12 [3,1,0,8,10,0,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step248979 : Forces 13 101 12 [3,1,11,8,10,0,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346092 : Forces 13 101 13 [3,1,0,8,10,11,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346093 : Forces 13 101 13 [3,1,12,8,10,11,0,9,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step346094 : Forces 13 101 13 [3,1,0,8,10,11,12,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step346095 : Forces 13 101 13 [3,1,0,8,10,11,0,9,6,12,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step248980 : Forces 13 101 12 [3,1,0,8,10,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346094⟩, True.intro⟩, True.intro⟩, step346095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346096 : Forces 13 101 13 [3,1,0,8,10,0,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346097 : Forces 13 101 13 [3,1,12,8,10,0,11,9,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step402454 : Forces 13 101 14 [3,1,0,8,10,12,11,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402455 : Forces 13 101 14 [3,1,13,8,10,12,11,9,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step402456 : Forces 13 101 14 [3,1,0,8,10,12,11,9,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step346098 : Forces 13 101 13 [3,1,0,8,10,12,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step402454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346099 : Forces 13 101 13 [3,1,0,8,10,0,11,9,6,12,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step248981 : Forces 13 101 12 [3,1,0,8,10,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346097⟩, True.intro⟩, True.intro⟩, step346098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248982 : Forces 13 101 12 [3,1,0,8,10,0,0,9,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162686 : Forces 13 101 11 [3,1,0,8,10,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step248978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248979⟩, True.intro⟩, True.intro⟩, step248980⟩, step248981⟩, True.intro⟩, True.intro⟩, step248982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248983 : Forces 13 101 12 [3,1,0,8,0,10,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248984 : Forces 13 101 12 [3,1,11,8,0,10,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346100 : Forces 13 101 13 [3,1,0,8,11,10,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346101 : Forces 13 101 13 [3,1,12,8,11,10,0,9,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step346102 : Forces 13 101 13 [3,1,0,8,11,10,12,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step346103 : Forces 13 101 13 [3,1,0,8,11,10,0,9,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248985 : Forces 13 101 12 [3,1,0,8,11,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346102⟩, True.intro⟩, True.intro⟩, step346103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346104 : Forces 13 101 13 [3,1,0,8,0,10,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346105 : Forces 13 101 13 [3,1,12,8,0,10,11,9,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step346106 : Forces 13 101 13 [3,1,0,8,12,10,11,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step346107 : Forces 13 101 13 [3,1,0,8,0,10,11,9,6,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step248986 : Forces 13 101 12 [3,1,0,8,0,10,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346105⟩, True.intro⟩, step346106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248987 : Forces 13 101 12 [3,1,0,8,0,10,0,9,6,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162687 : Forces 13 101 11 [3,1,0,8,0,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step248983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248984⟩, True.intro⟩, step248985⟩, True.intro⟩, step248986⟩, True.intro⟩, True.intro⟩, step248987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248988 : Forces 13 101 12 [3,1,0,8,0,0,10,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248989 : Forces 13 101 12 [3,1,11,8,0,0,10,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step248990 : Forces 13 101 12 [3,1,0,8,11,0,10,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step346108 : Forces 13 101 13 [3,1,0,8,0,11,10,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346109 : Forces 13 101 13 [3,1,12,8,0,11,10,9,6,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step402457 : Forces 13 101 14 [3,1,0,8,12,11,10,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402458 : Forces 13 101 14 [3,1,13,8,12,11,10,9,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402459 : Forces 13 101 14 [3,1,0,8,12,11,10,9,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step346110 : Forces 13 101 13 [3,1,0,8,12,11,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step402457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346111 : Forces 13 101 13 [3,1,0,8,0,11,10,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step248991 : Forces 13 101 12 [3,1,0,8,0,11,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346109⟩, True.intro⟩, step346110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248992 : Forces 13 101 12 [3,1,0,8,0,0,10,9,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step162688 : Forces 13 101 11 [3,1,0,8,0,0,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step248988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248989⟩, True.intro⟩, step248990⟩, step248991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162689 : Forces 13 101 11 [3,1,0,8,0,0,0,9,6,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step97072 : Forces 13 101 10 [3,1,0,8,0,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step162684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162685⟩, True.intro⟩, step162686⟩, step162687⟩, step162688⟩, True.intro⟩, True.intro⟩, step162689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97073 : Forces 13 101 10 [3,1,0,8,0,0,0,0,6,9,5,2] [] Required := by
  refine priced 5 [(1,p 0xaa679e314824418818c2)] ?_
  decide +kernel

theorem step47233 : Forces 13 101 9 [3,1,0,8,0,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step97067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97068⟩, True.intro⟩, step97069⟩, step97070⟩, step97071⟩, step97072⟩, True.intro⟩, step97073⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
