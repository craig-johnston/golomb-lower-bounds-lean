import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23313 : Forces 13 101 9 [1,2,0,0,5,0,0,0,6,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23314 : Forces 13 101 9 [1,2,8,0,5,0,0,0,6,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step52086 : Forces 13 101 10 [1,2,0,8,5,0,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step52087 : Forces 13 101 10 [1,2,9,8,5,0,0,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103082 : Forces 13 101 11 [1,2,0,8,5,9,0,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103083 : Forces 13 101 11 [1,2,10,8,5,9,0,0,6,0,7,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step103084 : Forces 13 101 11 [1,2,0,8,5,9,10,0,6,0,7,4] [] Required := by
  refine priced 10003 [(667,p 0xc98a4992907128309414420834618830c2),(222,p 0x32629254941c420c2c518828c2),(1778,p 0x5294)] ?_
  decide +kernel

theorem step103085 : Forces 13 101 11 [1,2,0,8,5,9,0,10,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step256436 : Forces 13 101 13 [1,2,0,8,5,9,0,0,6,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step256437 : Forces 13 101 13 [1,2,12,8,5,9,0,0,6,10,7,4] [] Required := by
  refine collision 1 5 8 12 27 ?_
  decide +kernel

theorem step256438 : Forces 13 101 13 [1,2,0,8,5,9,12,0,6,10,7,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step256439 : Forces 13 101 13 [1,2,0,8,5,9,0,12,6,10,7,4] [] Required := by
  refine priced 9997 [(476,p 0xa92730839441c834618830c2),(476,p 0x992730839439c82c518828c2),(477,p 0x39ce)] ?_
  decide +kernel

theorem step168941 : Forces 13 101 12 [1,2,0,8,5,9,0,0,6,10,7,4] [] Required := by
  refine splitGap ?_ step256436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256438⟩, step256439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103086 : Forces 13 101 11 [1,2,0,8,5,9,0,0,6,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168941
  decide +kernel

theorem step52088 : Forces 13 101 10 [1,2,0,8,5,9,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103084⟩, step103085⟩, True.intro⟩, step103086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103087 : Forces 13 101 11 [1,2,0,8,5,0,9,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103088 : Forces 13 101 11 [1,2,10,8,5,0,9,0,6,0,7,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step256440 : Forces 13 101 13 [1,2,0,8,5,10,9,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256441 : Forces 13 101 13 [1,2,12,8,5,10,9,0,6,0,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step256442 : Forces 13 101 13 [1,2,0,8,5,10,9,12,6,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step256443 : Forces 13 101 13 [1,2,0,8,5,10,9,0,6,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step168942 : Forces 13 101 12 [1,2,0,8,5,10,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256442⟩, True.intro⟩, step256443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103089 : Forces 13 101 11 [1,2,0,8,5,10,9,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168942
  decide +kernel

theorem step103090 : Forces 13 101 11 [1,2,0,8,5,0,9,10,6,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step103091 : Forces 13 101 11 [1,2,0,8,5,0,9,0,6,10,7,4] [] Required := by
  refine priced 10001 [(556,p 0x32520e4c831439882c518828c2),(555,p 0x2e4a0e44731439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step52089 : Forces 13 101 10 [1,2,0,8,5,0,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103088⟩, True.intro⟩, True.intro⟩, step103089⟩, True.intro⟩, step103090⟩, True.intro⟩, step103091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52090 : Forces 13 101 10 [1,2,0,8,5,0,0,9,6,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step52091 : Forces 13 101 10 [1,2,0,8,5,0,0,0,6,9,7,4] [] Required := by
  refine priced 9999 [(444,p 0x6554c831439882c518828c2),(667,p 0x5d344731439882c518828c2),(445,p 0x2279a318a),(444,p 0x1e318c)] ?_
  decide +kernel

theorem step23315 : Forces 13 101 9 [1,2,0,8,5,0,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step52086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52087⟩, True.intro⟩, True.intro⟩, step52088⟩, step52089⟩, step52090⟩, True.intro⟩, step52091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52092 : Forces 13 101 10 [1,2,0,0,5,8,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52093 : Forces 13 101 10 [1,2,9,0,5,8,0,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103092 : Forces 13 101 11 [1,2,0,9,5,8,0,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103093 : Forces 13 101 11 [1,2,10,9,5,8,0,0,6,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step103094 : Forces 13 101 11 [1,2,0,9,5,8,10,0,6,0,7,4] [] Required := by
  refine priced 10003 [(667,p 0xc98a4992907128309414420834618830c2),(222,p 0x32629254941c420c2c518828c2),(1778,p 0x5294)] ?_
  decide +kernel

theorem step103095 : Forces 13 101 11 [1,2,0,9,5,8,0,10,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step256444 : Forces 13 101 13 [1,2,0,9,5,8,0,0,6,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step256445 : Forces 13 101 13 [1,2,12,9,5,8,0,0,6,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step432458 : Forces 13 101 16 [1,2,0,9,5,8,12,0,6,10,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step432459 : Forces 13 101 16 [1,2,15,9,5,8,12,0,6,10,7,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432460 : Forces 13 101 16 [1,2,0,9,5,8,12,15,6,10,7,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step404536 : Forces 13 101 15 [1,2,0,9,5,8,12,0,6,10,7,4] [] Required := by
  refine splitGap ?_ step432458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350352 : Forces 13 101 14 [1,2,0,9,5,8,12,0,6,10,7,4] [] Required := by
  refine advance 3 5 ?_ step404536
  decide +kernel

theorem step256446 : Forces 13 101 13 [1,2,0,9,5,8,12,0,6,10,7,4] [] Required := by
  refine advance 4 6 ?_ step350352
  decide +kernel

theorem step256447 : Forces 13 101 13 [1,2,0,9,5,8,0,12,6,10,7,4] [] Required := by
  refine priced 9997 [(833,p 0xa92730939439c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step168943 : Forces 13 101 12 [1,2,0,9,5,8,0,0,6,10,7,4] [] Required := by
  refine splitGap ?_ step256444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256446⟩, step256447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103096 : Forces 13 101 11 [1,2,0,9,5,8,0,0,6,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168943
  decide +kernel

theorem step52094 : Forces 13 101 10 [1,2,0,9,5,8,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103094⟩, step103095⟩, True.intro⟩, step103096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103097 : Forces 13 101 11 [1,2,0,0,5,8,9,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103098 : Forces 13 101 11 [1,2,10,0,5,8,9,0,6,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step256448 : Forces 13 101 13 [1,2,0,10,5,8,9,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256449 : Forces 13 101 13 [1,2,12,10,5,8,9,0,6,0,7,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step256450 : Forces 13 101 13 [1,2,0,10,5,8,9,12,6,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step256451 : Forces 13 101 13 [1,2,0,10,5,8,9,0,6,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step168944 : Forces 13 101 12 [1,2,0,10,5,8,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256450⟩, True.intro⟩, step256451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103099 : Forces 13 101 11 [1,2,0,10,5,8,9,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168944
  decide +kernel

theorem step256452 : Forces 13 101 13 [1,2,0,0,5,8,9,10,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256453 : Forces 13 101 13 [1,2,12,0,5,8,9,10,6,0,7,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step256454 : Forces 13 101 13 [1,2,0,12,5,8,9,10,6,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step256455 : Forces 13 101 13 [1,2,0,0,5,8,9,10,6,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step168945 : Forces 13 101 12 [1,2,0,0,5,8,9,10,6,0,7,4] [] Required := by
  refine splitGap ?_ step256452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256453⟩, step256454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103100 : Forces 13 101 11 [1,2,0,0,5,8,9,10,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168945
  decide +kernel

theorem step103101 : Forces 13 101 11 [1,2,0,0,5,8,9,0,6,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step52095 : Forces 13 101 10 [1,2,0,0,5,8,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103098⟩, step103099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103100⟩, True.intro⟩, step103101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103102 : Forces 13 101 11 [1,2,0,0,5,8,0,9,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step103103 : Forces 13 101 11 [1,2,10,0,5,8,0,9,6,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step103104 : Forces 13 101 11 [1,2,0,10,5,8,0,9,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step103105 : Forces 13 101 11 [1,2,0,0,5,8,10,9,6,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step256456 : Forces 13 101 13 [1,2,0,0,5,8,0,9,6,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256457 : Forces 13 101 13 [1,2,12,0,5,8,0,9,6,10,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256458 : Forces 13 101 13 [1,2,0,12,5,8,0,9,6,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256459 : Forces 13 101 13 [1,2,0,0,5,8,12,9,6,10,7,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step168946 : Forces 13 101 12 [1,2,0,0,5,8,0,9,6,10,7,4] [] Required := by
  refine splitGap ?_ step256456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256457⟩, step256458⟩, True.intro⟩, True.intro⟩, step256459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103106 : Forces 13 101 11 [1,2,0,0,5,8,0,9,6,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168946
  decide +kernel

theorem step52096 : Forces 13 101 10 [1,2,0,0,5,8,0,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step103102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103103⟩, step103104⟩, True.intro⟩, True.intro⟩, step103105⟩, True.intro⟩, True.intro⟩, step103106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103107 : Forces 13 101 11 [1,2,0,0,5,8,0,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step103108 : Forces 13 101 11 [1,2,10,0,5,8,0,0,6,9,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step103109 : Forces 13 101 11 [1,2,0,10,5,8,0,0,6,9,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step103110 : Forces 13 101 11 [1,2,0,0,5,8,10,0,6,9,7,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step103111 : Forces 13 101 11 [1,2,0,0,5,8,0,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52097 : Forces 13 101 10 [1,2,0,0,5,8,0,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step103107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103108⟩, step103109⟩, True.intro⟩, True.intro⟩, step103110⟩, step103111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23316 : Forces 13 101 9 [1,2,0,0,5,8,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step52092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52093⟩, step52094⟩, True.intro⟩, True.intro⟩, step52095⟩, step52096⟩, True.intro⟩, step52097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52098 : Forces 13 101 10 [1,2,0,0,5,0,8,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52099 : Forces 13 101 10 [1,2,9,0,5,0,8,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103112 : Forces 13 101 11 [1,2,0,9,5,0,8,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103113 : Forces 13 101 11 [1,2,10,9,5,0,8,0,6,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step256460 : Forces 13 101 13 [1,2,0,9,5,10,8,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256461 : Forces 13 101 13 [1,2,12,9,5,10,8,0,6,0,7,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step256462 : Forces 13 101 13 [1,2,0,9,5,10,8,12,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step256463 : Forces 13 101 13 [1,2,0,9,5,10,8,0,6,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step168947 : Forces 13 101 12 [1,2,0,9,5,10,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256462⟩, True.intro⟩, step256463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103114 : Forces 13 101 11 [1,2,0,9,5,10,8,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168947
  decide +kernel

theorem step103115 : Forces 13 101 11 [1,2,0,9,5,0,8,10,6,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step256464 : Forces 13 101 13 [1,2,0,9,5,0,8,0,6,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256465 : Forces 13 101 13 [1,2,12,9,5,0,8,0,6,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step256466 : Forces 13 101 13 [1,2,0,9,5,12,8,0,6,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256467 : Forces 13 101 13 [1,2,0,9,5,0,8,12,6,10,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168948 : Forces 13 101 12 [1,2,0,9,5,0,8,0,6,10,7,4] [] Required := by
  refine splitGap ?_ step256464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256465⟩, True.intro⟩, True.intro⟩, step256466⟩, True.intro⟩, step256467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103116 : Forces 13 101 11 [1,2,0,9,5,0,8,0,6,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168948
  decide +kernel

theorem step52100 : Forces 13 101 10 [1,2,0,9,5,0,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103113⟩, True.intro⟩, True.intro⟩, step103114⟩, True.intro⟩, step103115⟩, True.intro⟩, step103116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103117 : Forces 13 101 11 [1,2,0,0,5,9,8,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103118 : Forces 13 101 11 [1,2,10,0,5,9,8,0,6,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step256468 : Forces 13 101 13 [1,2,0,10,5,9,8,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256469 : Forces 13 101 13 [1,2,12,10,5,9,8,0,6,0,7,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step256470 : Forces 13 101 13 [1,2,0,10,5,9,8,12,6,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step350353 : Forces 13 101 14 [1,2,0,10,5,9,8,0,6,12,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350354 : Forces 13 101 14 [1,2,13,10,5,9,8,0,6,12,7,4] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step350355 : Forces 13 101 14 [1,2,0,10,5,9,8,13,6,12,7,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step256471 : Forces 13 101 13 [1,2,0,10,5,9,8,0,6,12,7,4] [] Required := by
  refine splitGap ?_ step350353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168949 : Forces 13 101 12 [1,2,0,10,5,9,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256470⟩, True.intro⟩, step256471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103119 : Forces 13 101 11 [1,2,0,10,5,9,8,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168949
  decide +kernel

theorem step103120 : Forces 13 101 11 [1,2,0,0,5,9,8,10,6,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step103121 : Forces 13 101 11 [1,2,0,0,5,9,8,0,6,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step52101 : Forces 13 101 10 [1,2,0,0,5,9,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103118⟩, step103119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103120⟩, True.intro⟩, step103121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103122 : Forces 13 101 11 [1,2,0,0,5,0,8,9,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step404537 : Forces 13 101 15 [1,2,10,0,5,0,8,9,6,0,7,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404538 : Forces 13 101 15 [1,2,10,14,5,0,8,9,6,0,7,4] [] Required := by
  refine priced 10003 [(952,p 0x64c52452904c83143188),(477,p 0x326292294822398a)] ?_
  decide +kernel

theorem step444578 : Forces 13 101 17 [1,2,10,0,5,14,8,9,6,0,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444579 : Forces 13 101 17 [1,2,10,16,5,14,8,9,6,0,7,4] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step444580 : Forces 13 101 17 [1,2,10,0,5,14,8,9,6,16,7,4] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step432461 : Forces 13 101 16 [1,2,10,0,5,14,8,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step444578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404539 : Forces 13 101 15 [1,2,10,0,5,14,8,9,6,0,7,4] [] Required := by
  refine advance 7 9 ?_ step432461
  decide +kernel

theorem step404540 : Forces 13 101 15 [1,2,10,0,5,0,8,9,6,14,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step350356 : Forces 13 101 14 [1,2,10,0,5,0,8,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step404537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404538⟩, True.intro⟩, step404539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256472 : Forces 13 101 13 [1,2,10,0,5,0,8,9,6,0,7,4] [] Required := by
  refine advance 0 3 ?_ step350356
  decide +kernel

theorem step168950 : Forces 13 101 12 [1,2,10,0,5,0,8,9,6,0,7,4] [] Required := by
  refine advance 1 3 ?_ step256472
  decide +kernel

theorem step103123 : Forces 13 101 11 [1,2,10,0,5,0,8,9,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168950
  decide +kernel

theorem step103124 : Forces 13 101 11 [1,2,0,10,5,0,8,9,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step103125 : Forces 13 101 11 [1,2,0,0,5,10,8,9,6,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step103126 : Forces 13 101 11 [1,2,0,0,5,0,8,9,6,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step52102 : Forces 13 101 10 [1,2,0,0,5,0,8,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step103122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103123⟩, step103124⟩, True.intro⟩, step103125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103127 : Forces 13 101 11 [1,2,0,0,5,0,8,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103128 : Forces 13 101 11 [1,2,10,0,5,0,8,0,6,9,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step103129 : Forces 13 101 11 [1,2,0,10,5,0,8,0,6,9,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step103130 : Forces 13 101 11 [1,2,0,0,5,10,8,0,6,9,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step103131 : Forces 13 101 11 [1,2,0,0,5,0,8,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52103 : Forces 13 101 10 [1,2,0,0,5,0,8,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step103127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103128⟩, step103129⟩, True.intro⟩, step103130⟩, True.intro⟩, step103131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23317 : Forces 13 101 9 [1,2,0,0,5,0,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step52098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52099⟩, step52100⟩, True.intro⟩, step52101⟩, True.intro⟩, step52102⟩, True.intro⟩, step52103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52104 : Forces 13 101 10 [1,2,0,0,5,0,0,8,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step52105 : Forces 13 101 10 [1,2,9,0,5,0,0,8,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52106 : Forces 13 101 10 [1,2,0,9,5,0,0,8,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step52107 : Forces 13 101 10 [1,2,0,0,5,9,0,8,6,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step52108 : Forces 13 101 10 [1,2,0,0,5,0,9,8,6,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step52109 : Forces 13 101 10 [1,2,0,0,5,0,0,8,6,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step23318 : Forces 13 101 9 [1,2,0,0,5,0,0,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step52104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52105⟩, step52106⟩, True.intro⟩, step52107⟩, step52108⟩, True.intro⟩, True.intro⟩, step52109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52110 : Forces 13 101 10 [1,2,0,0,5,0,0,0,6,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step52111 : Forces 13 101 10 [1,2,9,0,5,0,0,0,6,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52112 : Forces 13 101 10 [1,2,0,9,5,0,0,0,6,8,7,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step52113 : Forces 13 101 10 [1,2,0,0,5,9,0,0,6,8,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step103132 : Forces 13 101 11 [1,2,0,0,5,0,9,0,6,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103133 : Forces 13 101 11 [1,2,10,0,5,0,9,0,6,8,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step103134 : Forces 13 101 11 [1,2,0,10,5,0,9,0,6,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103135 : Forces 13 101 11 [1,2,0,0,5,10,9,0,6,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step103136 : Forces 13 101 11 [1,2,0,0,5,0,9,10,6,8,7,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step52114 : Forces 13 101 10 [1,2,0,0,5,0,9,0,6,8,7,4] [] Required := by
  refine splitGap ?_ step103132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103133⟩, step103134⟩, True.intro⟩, step103135⟩, True.intro⟩, step103136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52115 : Forces 13 101 10 [1,2,0,0,5,0,0,9,6,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23319 : Forces 13 101 9 [1,2,0,0,5,0,0,0,6,8,7,4] [] Required := by
  refine splitGap ?_ step52110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52111⟩, step52112⟩, True.intro⟩, step52113⟩, step52114⟩, step52115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10756 : Forces 13 101 8 [1,2,0,0,5,0,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step23313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23314⟩, step23315⟩, True.intro⟩, step23316⟩, step23317⟩, step23318⟩, True.intro⟩, step23319⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
