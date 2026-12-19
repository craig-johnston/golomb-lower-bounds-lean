import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6158 : Forces 13 101 7 [1,0,0,0,4,0,0,0,2,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step61334 : Forces 13 101 10 [1,6,0,0,4,0,0,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step114049 : Forces 13 101 11 [1,6,9,0,4,0,0,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step114050 : Forces 13 101 11 [1,6,9,10,4,0,0,0,2,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0x19314932ca6498a1cc40c61863083182),(123,p 0x193149329a6498a1cc40c61863083182),(247,p 0x64c524ca699262873103186),(618,p 0x1931492699e398a)] ?_
  decide +kernel

theorem step181976 : Forces 13 101 12 [1,6,9,0,4,10,0,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181977 : Forces 13 101 12 [1,6,9,11,4,10,0,0,2,0,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step269739 : Forces 13 101 13 [1,6,9,0,4,10,11,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269740 : Forces 13 101 13 [1,6,9,12,4,10,11,0,2,0,5,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step269741 : Forces 13 101 13 [1,6,9,0,4,10,11,12,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269742 : Forces 13 101 13 [1,6,9,0,4,10,11,0,2,12,5,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step181978 : Forces 13 101 12 [1,6,9,0,4,10,11,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269741⟩, True.intro⟩, step269742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181979 : Forces 13 101 12 [1,6,9,0,4,10,0,11,2,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939468c41852082902),(527,p 0xc98a48c520992730939468a41852082902)] ?_
  decide +kernel

theorem step181980 : Forces 13 101 12 [1,6,9,0,4,10,0,0,2,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step114051 : Forces 13 101 11 [1,6,9,0,4,10,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step181976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181977⟩, True.intro⟩, True.intro⟩, step181978⟩, step181979⟩, True.intro⟩, step181980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181981 : Forces 13 101 12 [1,6,9,0,4,0,10,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181982 : Forces 13 101 12 [1,6,9,11,4,0,10,0,2,0,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step181983 : Forces 13 101 12 [1,6,9,0,4,11,10,0,2,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step181984 : Forces 13 101 12 [1,6,9,0,4,0,10,11,2,0,5,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step181985 : Forces 13 101 12 [1,6,9,0,4,0,10,0,2,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step114052 : Forces 13 101 11 [1,6,9,0,4,0,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step181981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181982⟩, True.intro⟩, step181983⟩, True.intro⟩, step181984⟩, True.intro⟩, step181985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114053 : Forces 13 101 11 [1,6,9,0,4,0,0,10,2,0,5,3] [] Required := by
  refine priced 9996 [(345,p 0x19314918a4174c931468c41852082902),(345,p 0x19314918a4134c931468c41852082902),(344,p 0x19314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step114054 : Forces 13 101 11 [1,6,9,0,4,0,0,0,2,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step61335 : Forces 13 101 10 [1,6,9,0,4,0,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114050⟩, True.intro⟩, step114051⟩, step114052⟩, step114053⟩, True.intro⟩, step114054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114055 : Forces 13 101 11 [1,6,0,9,4,0,0,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step114056 : Forces 13 101 11 [1,6,10,9,4,0,0,0,2,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0x19314932ca6498a1cc40c61863083182),(123,p 0x193149329a6498a1cc40c61863083182),(247,p 0x64c524ca699262873103186),(618,p 0x1931492699e398a)] ?_
  decide +kernel

theorem step181986 : Forces 13 101 12 [1,6,0,9,4,10,0,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181987 : Forces 13 101 12 [1,6,11,9,4,10,0,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step269743 : Forces 13 101 13 [1,6,0,9,4,10,11,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269744 : Forces 13 101 13 [1,6,12,9,4,10,11,0,2,0,5,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step269745 : Forces 13 101 13 [1,6,0,9,4,10,11,12,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269746 : Forces 13 101 13 [1,6,0,9,4,10,11,0,2,12,5,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step181988 : Forces 13 101 12 [1,6,0,9,4,10,11,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269745⟩, True.intro⟩, step269746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181989 : Forces 13 101 12 [1,6,0,9,4,10,0,11,2,0,5,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step181990 : Forces 13 101 12 [1,6,0,9,4,10,0,0,2,11,5,3] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step114057 : Forces 13 101 11 [1,6,0,9,4,10,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step181986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181988⟩, step181989⟩, True.intro⟩, step181990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181991 : Forces 13 101 12 [1,6,0,9,4,0,10,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181992 : Forces 13 101 12 [1,6,11,9,4,0,10,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269747 : Forces 13 101 13 [1,6,0,9,4,11,10,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269748 : Forces 13 101 13 [1,6,12,9,4,11,10,0,2,0,5,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step269749 : Forces 13 101 13 [1,6,0,9,4,11,10,12,2,0,5,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step269750 : Forces 13 101 13 [1,6,0,9,4,11,10,0,2,12,5,3] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step181993 : Forces 13 101 12 [1,6,0,9,4,11,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269749⟩, True.intro⟩, step269750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181994 : Forces 13 101 12 [1,6,0,9,4,0,10,11,2,0,5,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step181995 : Forces 13 101 12 [1,6,0,9,4,0,10,0,2,11,5,3] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step114058 : Forces 13 101 11 [1,6,0,9,4,0,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step181991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181992⟩, True.intro⟩, True.intro⟩, step181993⟩, True.intro⟩, step181994⟩, True.intro⟩, step181995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114059 : Forces 13 101 11 [1,6,0,9,4,0,0,10,2,0,5,3] [] Required := by
  refine priced 28 [(1,p 0x19314918a4154c9314418834518828c2),(2,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step114060 : Forces 13 101 11 [1,6,0,9,4,0,0,0,2,10,5,3] [] Required := by
  refine priced 10000 [(833,p 0x6554c731439882c518828c2),(834,p 0x4cf3c631431881c318818c2)] ?_
  decide +kernel

theorem step61336 : Forces 13 101 10 [1,6,0,9,4,0,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114056⟩, True.intro⟩, True.intro⟩, step114057⟩, step114058⟩, step114059⟩, True.intro⟩, step114060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114061 : Forces 13 101 11 [1,6,0,0,4,9,0,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step181996 : Forces 13 101 12 [1,6,10,0,4,9,0,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181997 : Forces 13 101 12 [1,6,10,11,4,9,0,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step269751 : Forces 13 101 13 [1,6,10,0,4,9,11,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269752 : Forces 13 101 13 [1,6,10,12,4,9,11,0,2,0,5,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step269753 : Forces 13 101 13 [1,6,10,0,4,9,11,12,2,0,5,3] [] Required := by
  refine priced 10004 [(870,p 0x19314918a40a51c78c41852082902),(217,p 0x64c5242908)] ?_
  decide +kernel

theorem step269754 : Forces 13 101 13 [1,6,10,0,4,9,11,0,2,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step181998 : Forces 13 101 12 [1,6,10,0,4,9,11,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269753⟩, True.intro⟩, step269754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181999 : Forces 13 101 12 [1,6,10,0,4,9,0,11,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182000 : Forces 13 101 12 [1,6,10,0,4,9,0,0,2,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step114062 : Forces 13 101 11 [1,6,10,0,4,9,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step181996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181997⟩, True.intro⟩, True.intro⟩, step181998⟩, step181999⟩, True.intro⟩, step182000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182001 : Forces 13 101 12 [1,6,0,10,4,9,0,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182002 : Forces 13 101 12 [1,6,11,10,4,9,0,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step269755 : Forces 13 101 13 [1,6,0,10,4,9,11,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269756 : Forces 13 101 13 [1,6,12,10,4,9,11,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step269757 : Forces 13 101 13 [1,6,0,10,4,9,11,12,2,0,5,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step269758 : Forces 13 101 13 [1,6,0,10,4,9,11,0,2,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step182003 : Forces 13 101 12 [1,6,0,10,4,9,11,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269757⟩, True.intro⟩, step269758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182004 : Forces 13 101 12 [1,6,0,10,4,9,0,11,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182005 : Forces 13 101 12 [1,6,0,10,4,9,0,0,2,11,5,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step114063 : Forces 13 101 11 [1,6,0,10,4,9,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182003⟩, step182004⟩, True.intro⟩, step182005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182006 : Forces 13 101 12 [1,6,0,0,4,9,10,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269759 : Forces 13 101 13 [1,6,11,0,4,9,10,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269760 : Forces 13 101 13 [1,6,11,12,4,9,10,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269761 : Forces 13 101 13 [1,6,11,0,4,9,10,12,2,0,5,3] [] Required := by
  refine priced 10004 [(870,p 0x19314918a40a51c78c41852082902),(217,p 0x64c5242908)] ?_
  decide +kernel

theorem step269762 : Forces 13 101 13 [1,6,11,0,4,9,10,0,2,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step182007 : Forces 13 101 12 [1,6,11,0,4,9,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269761⟩, True.intro⟩, step269762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269763 : Forces 13 101 13 [1,6,0,11,4,9,10,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269764 : Forces 13 101 13 [1,6,12,11,4,9,10,0,2,0,5,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step269765 : Forces 13 101 13 [1,6,0,11,4,9,10,12,2,0,5,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step269766 : Forces 13 101 13 [1,6,0,11,4,9,10,0,2,12,5,3] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step182008 : Forces 13 101 12 [1,6,0,11,4,9,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269765⟩, True.intro⟩, step269766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182009 : Forces 13 101 12 [1,6,0,0,4,9,10,11,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182010 : Forces 13 101 12 [1,6,0,0,4,9,10,0,2,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step114064 : Forces 13 101 11 [1,6,0,0,4,9,10,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182007⟩, step182008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182009⟩, True.intro⟩, step182010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114065 : Forces 13 101 11 [1,6,0,0,4,9,0,10,2,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728d34518828c2),(527,p 0x19314918a41324e612728d2c518828c2)] ?_
  decide +kernel

theorem step114066 : Forces 13 101 11 [1,6,0,0,4,9,0,0,2,10,5,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61337 : Forces 13 101 10 [1,6,0,0,4,9,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114062⟩, step114063⟩, True.intro⟩, True.intro⟩, step114064⟩, step114065⟩, True.intro⟩, step114066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114067 : Forces 13 101 11 [1,6,0,0,4,0,9,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step182011 : Forces 13 101 12 [1,6,10,0,4,0,9,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182012 : Forces 13 101 12 [1,6,10,11,4,0,9,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269767 : Forces 13 101 13 [1,6,10,0,4,11,9,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269768 : Forces 13 101 13 [1,6,10,12,4,11,9,0,2,0,5,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step269769 : Forces 13 101 13 [1,6,10,0,4,11,9,12,2,0,5,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c78c41852082902)] ?_
  decide +kernel

theorem step269770 : Forces 13 101 13 [1,6,10,0,4,11,9,0,2,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step182013 : Forces 13 101 12 [1,6,10,0,4,11,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269769⟩, True.intro⟩, step269770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182014 : Forces 13 101 12 [1,6,10,0,4,0,9,11,2,0,5,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step182015 : Forces 13 101 12 [1,6,10,0,4,0,9,0,2,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step114068 : Forces 13 101 11 [1,6,10,0,4,0,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182012⟩, True.intro⟩, step182013⟩, True.intro⟩, step182014⟩, True.intro⟩, step182015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182016 : Forces 13 101 12 [1,6,0,10,4,0,9,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step182017 : Forces 13 101 12 [1,6,11,10,4,0,9,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269771 : Forces 13 101 13 [1,6,0,10,4,11,9,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269772 : Forces 13 101 13 [1,6,12,10,4,11,9,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step269773 : Forces 13 101 13 [1,6,0,10,4,11,9,12,2,0,5,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step269774 : Forces 13 101 13 [1,6,0,10,4,11,9,0,2,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step182018 : Forces 13 101 12 [1,6,0,10,4,11,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269773⟩, True.intro⟩, step269774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182019 : Forces 13 101 12 [1,6,0,10,4,0,9,11,2,0,5,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step182020 : Forces 13 101 12 [1,6,0,10,4,0,9,0,2,11,5,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step114069 : Forces 13 101 11 [1,6,0,10,4,0,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182017⟩, True.intro⟩, True.intro⟩, step182018⟩, True.intro⟩, step182019⟩, True.intro⟩, step182020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182021 : Forces 13 101 12 [1,6,0,0,4,10,9,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269775 : Forces 13 101 13 [1,6,11,0,4,10,9,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269776 : Forces 13 101 13 [1,6,11,12,4,10,9,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269777 : Forces 13 101 13 [1,6,11,0,4,10,9,12,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269778 : Forces 13 101 13 [1,6,11,0,4,10,9,0,2,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step182022 : Forces 13 101 12 [1,6,11,0,4,10,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269777⟩, True.intro⟩, step269778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269779 : Forces 13 101 13 [1,6,0,11,4,10,9,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269780 : Forces 13 101 13 [1,6,12,11,4,10,9,0,2,0,5,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step269781 : Forces 13 101 13 [1,6,0,11,4,10,9,12,2,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269782 : Forces 13 101 13 [1,6,0,11,4,10,9,0,2,12,5,3] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step182023 : Forces 13 101 12 [1,6,0,11,4,10,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269781⟩, True.intro⟩, step269782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182024 : Forces 13 101 12 [1,6,0,0,4,10,9,11,2,0,5,3] [] Required := by
  refine priced 40 [(3,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d2c418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step182025 : Forces 13 101 12 [1,6,0,0,4,10,9,0,2,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step114070 : Forces 13 101 11 [1,6,0,0,4,10,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step182021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182022⟩, step182023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182024⟩, True.intro⟩, step182025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114071 : Forces 13 101 11 [1,6,0,0,4,0,9,10,2,0,5,3] [] Required := by
  refine priced 21 [(1,p 0x19314918a40b51c992628f34518828c2),(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step114072 : Forces 13 101 11 [1,6,0,0,4,0,9,0,2,10,5,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628b2c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61338 : Forces 13 101 10 [1,6,0,0,4,0,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114068⟩, step114069⟩, True.intro⟩, step114070⟩, True.intro⟩, step114071⟩, True.intro⟩, step114072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61339 : Forces 13 101 10 [1,6,0,0,4,0,0,9,2,0,5,3] [] Required := by
  refine priced 10000 [(333,p 0x32629231482e992628f34518828c2),(334,p 0x32629231482a992628d34518828c2),(333,p 0x326292314826990628d2c518828c2),(333,p 0x631818c6)] ?_
  decide +kernel

theorem step61340 : Forces 13 101 10 [1,6,0,0,4,0,0,0,2,9,5,3] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step28778 : Forces 13 101 9 [1,6,0,0,4,0,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61335⟩, step61336⟩, True.intro⟩, step61337⟩, step61338⟩, step61339⟩, True.intro⟩, step61340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13186 : Forces 13 101 8 [1,6,0,0,4,0,0,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28778
  decide +kernel

theorem step6159 : Forces 13 101 7 [1,6,0,0,4,0,0,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step13186
  decide +kernel

theorem step13187 : Forces 13 101 8 [1,0,6,0,4,0,0,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step13188 : Forces 13 101 8 [1,7,6,0,4,0,0,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13189 : Forces 13 101 8 [1,0,6,7,4,0,0,0,2,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step13190 : Forces 13 101 8 [1,0,6,0,4,7,0,0,2,0,5,3] [] Required := by
  refine priced 9998 [(357,p 0x32629265524e612728f18831a3082),(357,p 0x32629265524e612728f1883162882),(476,p 0x3262924d11ce60e728b10830e1882),(239,p 0x1ce70a1082),(595,p 0xa1082)] ?_
  decide +kernel

theorem step13191 : Forces 13 101 8 [1,0,6,0,4,0,7,0,2,0,5,3] [] Required := by
  refine priced 10000 [(208,p 0x32629264a41c992628f1c831a3082),(417,p 0x32629264a41c992628f1883162882),(625,p 0x3262924c941c78e628b14830e1882),(1042,p 0xa1082)] ?_
  decide +kernel

theorem step13192 : Forces 13 101 8 [1,0,6,0,4,0,0,7,2,0,5,3] [] Required := by
  refine priced 9999 [(89,p 0x326292314832a9262911883162882),(179,p 0x326292314832a92628d1883162882),(89,p 0x32629231482a992628d1883162882),(625,p 0x326292314826990628d1883162882),(89,p 0x4d118c50e1882)] ?_
  decide +kernel

theorem step13193 : Forces 13 101 8 [1,0,6,0,4,0,0,0,2,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step6160 : Forces 13 101 7 [1,0,6,0,4,0,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13188⟩, True.intro⟩, step13189⟩, True.intro⟩, step13190⟩, step13191⟩, step13192⟩, True.intro⟩, step13193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6161 : Forces 13 101 7 [1,0,0,6,4,0,0,0,2,0,5,3] [] Required := by
  refine priced 20 [(2,p 0x64c524caa98e62873106962882),(1,p 0x3cd18c50a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step6162 : Forces 13 101 7 [1,0,0,0,4,6,0,0,2,0,5,3] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e6962882),(666,p 0x64c5249a639cc1ce51a48e1882),(667,p 0x38a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step13194 : Forces 13 101 8 [1,0,0,0,4,0,6,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step13195 : Forces 13 101 8 [1,7,0,0,4,0,6,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13196 : Forces 13 101 8 [1,0,7,0,4,0,6,0,2,0,5,3] [] Required := by
  refine priced 10000 [(208,p 0x32629264a41c992628f1c831a3082),(417,p 0x32629264a41c992628f1883162882),(625,p 0x3262924c941c78e628b14830e1882),(1042,p 0xa1082)] ?_
  decide +kernel

theorem step13197 : Forces 13 101 8 [1,0,0,7,4,0,6,0,2,0,5,3] [] Required := by
  refine priced 10003 [(37,p 0x32629264c41ca92628931079e3882),(406,p 0x32629264c41c99262883105962882),(184,p 0x3262924c941c88e62873105962882),(591,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step13198 : Forces 13 101 8 [1,0,0,0,4,7,6,0,2,0,5,3] [] Required := by
  refine priced 4998 [(128,p 0x32629264c41c5a0c29052679e3882),(513,p 0x193149264a0e21061a58e1882),(513,p 0x38a1082)] ?_
  decide +kernel

theorem step13199 : Forces 13 101 8 [1,0,0,0,4,0,6,7,2,0,5,3] [] Required := by
  refine priced 9996 [(172,p 0x326292314818a39524c51e5962882),(690,p 0x19314918a41320c51e5962882),(172,p 0x19314918a41320c51e5922082),(115,p 0x3c631438a1082)] ?_
  decide +kernel

theorem step13200 : Forces 13 101 8 [1,0,0,0,4,0,6,0,2,7,5,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step6163 : Forces 13 101 7 [1,0,0,0,4,0,6,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13195⟩, step13196⟩, step13197⟩, True.intro⟩, step13198⟩, True.intro⟩, step13199⟩, True.intro⟩, step13200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6164 : Forces 13 101 7 [1,0,0,0,4,0,0,6,2,0,5,3] [] Required := by
  refine collision 7 9 10 12 8 ?_
  decide +kernel

theorem step6165 : Forces 13 101 7 [1,0,0,0,4,0,0,0,2,6,5,3] [] Required := by
  refine collision 8 10 10 12 8 ?_
  decide +kernel

theorem step2374 : Forces 13 101 6 [1,0,0,0,4,0,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step6158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6159⟩, step6160⟩, step6161⟩, True.intro⟩, step6162⟩, step6163⟩, step6164⟩, True.intro⟩, step6165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2375 : Forces 13 101 6 [1,0,0,0,0,4,0,0,2,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939889e5962882),(1,p 0x32c98a4934c839879a4922082),(1,p 0xc98a51344739869638e1882)] ?_
  decide +kernel

end Pure13L101
