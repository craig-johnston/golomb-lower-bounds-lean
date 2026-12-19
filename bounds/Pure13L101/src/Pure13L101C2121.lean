import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3838 : Forces 13 101 6 [3,0,0,0,1,0,4,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839320c51e5962882),(1,p 0x32cb299283911cc51a4922082),(1,p 0x32ca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step9781 : Forces 13 101 7 [3,5,0,0,1,0,4,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21196 : Forces 13 101 8 [3,5,6,0,1,0,4,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step21197 : Forces 13 101 8 [3,5,6,7,1,0,4,0,0,0,0,2] [] Required := by
  refine collision 0 2 3 5 8 ?_
  decide +kernel

theorem step21198 : Forces 13 101 8 [3,5,6,0,1,7,4,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step21199 : Forces 13 101 8 [3,5,6,0,1,0,4,7,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step21200 : Forces 13 101 8 [3,5,6,0,1,0,4,0,7,0,0,2] [] Required := by
  refine priced 10004 [(114,p 0x659314932620e4c931478c41852082902),(454,p 0x65931492a520e4c931478c41852082902),(114,p 0x65931492a520e4c931468a41852082902),(682,p 0x1964c524992838f1cc5162906),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step21201 : Forces 13 101 8 [3,5,6,0,1,0,4,0,0,7,0,2] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8caa520e44831478e41862082902),(615,p 0x64c5a8caa520e44831458a41852082902),(154,p 0x64c5a8caa4a0e44831458a41852082902),(923,p 0x64c5a8aa6420e3c73142908),(769,p 0x5ad6)] ?_
  decide +kernel

theorem step164961 : Forces 13 101 11 [3,5,6,0,1,0,4,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step164962 : Forces 13 101 11 [3,5,6,10,1,0,4,0,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step164963 : Forces 13 101 11 [3,5,6,0,1,10,4,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step164964 : Forces 13 101 11 [3,5,6,0,1,0,4,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step348389 : Forces 13 101 13 [3,5,6,0,1,0,4,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step348390 : Forces 13 101 13 [3,5,6,12,1,0,4,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step348391 : Forces 13 101 13 [3,5,6,0,1,12,4,0,10,0,7,2] [] Required := by
  refine priced 9998 [(833,p 0xc98a495250710830841478c41862082902),(4167,p 0xa5284210)] ?_
  decide +kernel

theorem step403426 : Forces 13 101 14 [3,5,6,0,1,0,4,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403427 : Forces 13 101 14 [3,5,6,13,1,0,4,12,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step403428 : Forces 13 101 14 [3,5,6,0,1,13,4,12,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step403429 : Forces 13 101 14 [3,5,6,0,1,0,4,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step348392 : Forces 13 101 13 [3,5,6,0,1,0,4,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step403426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403427⟩, True.intro⟩, step403428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403430 : Forces 13 101 14 [3,5,6,0,1,0,4,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step403431 : Forces 13 101 14 [3,5,6,13,1,0,4,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step403432 : Forces 13 101 14 [3,5,6,0,1,13,4,0,10,12,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step444410 : Forces 13 101 16 [3,5,6,0,1,0,4,13,10,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444411 : Forces 13 101 16 [3,5,6,15,1,0,4,13,10,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step444412 : Forces 13 101 16 [3,5,6,0,1,15,4,13,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step431867 : Forces 13 101 15 [3,5,6,0,1,0,4,13,10,12,7,2] [] Required := by
  refine splitGap ?_ step444410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444411⟩, True.intro⟩, step444412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403433 : Forces 13 101 14 [3,5,6,0,1,0,4,13,10,12,7,2] [] Required := by
  refine advance 0 3 ?_ step431867
  decide +kernel

theorem step348393 : Forces 13 101 13 [3,5,6,0,1,0,4,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step403430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403431⟩, True.intro⟩, step403432⟩, True.intro⟩, step403433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252172 : Forces 13 101 12 [3,5,6,0,1,0,4,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step348389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348390⟩, True.intro⟩, step348391⟩, True.intro⟩, step348392⟩, True.intro⟩, step348393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164965 : Forces 13 101 11 [3,5,6,0,1,0,4,0,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step252172
  decide +kernel

theorem step164966 : Forces 13 101 11 [3,5,6,0,1,0,4,0,0,10,7,2] [] Required := by
  refine priced 11 [(1,p 0xcaa520e44831468a41852082902),(1,p 0xaa2420e3c73142908),(1,p 0x264210)] ?_
  decide +kernel

theorem step98892 : Forces 13 101 10 [3,5,6,0,1,0,4,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step164961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164962⟩, True.intro⟩, step164963⟩, True.intro⟩, step164964⟩, step164965⟩, step164966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48438 : Forces 13 101 9 [3,5,6,0,1,0,4,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step98892
  decide +kernel

theorem step21202 : Forces 13 101 8 [3,5,6,0,1,0,4,0,0,0,7,2] [] Required := by
  refine advance 0 2 ?_ step48438
  decide +kernel

theorem step9782 : Forces 13 101 7 [3,5,6,0,1,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step21196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21197⟩, True.intro⟩, step21198⟩, True.intro⟩, step21199⟩, step21200⟩, step21201⟩, step21202⟩, True.intro⟩
  decide +kernel

theorem step9783 : Forces 13 101 7 [3,5,0,6,1,0,4,0,0,0,0,2] [] Required := by
  refine priced 9999 [(179,p 0xcb2cb2520e4c8314418834618828c2),(357,p 0xcb2cb24a0e44831439882c518828c2),(178,p 0xcb2caa4a0e44831439882c518828c2),(357,p 0xcb2caa4a0e44731439882c518828c2),(1072,p 0x6554c8420318c),(178,p 0x64a5284210)] ?_
  decide +kernel

theorem step9784 : Forces 13 101 7 [3,5,0,0,1,6,4,0,0,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0xcb2cb2520e250612828f34618830c2),(666,p 0x32caa990838b1c318818c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step9785 : Forces 13 101 7 [3,5,0,0,1,0,4,6,0,0,0,2] [] Required := by
  refine priced 9998 [(538,p 0xcb2c98940c49c992629134518828c2),(154,p 0xcb2c94940a49c890628f2c518828c2),(154,p 0xcb2b94940949c890628d2c518828c2),(308,p 0x196494a478e628b1c318818c2),(461,p 0x19294a0e18c4)] ?_
  decide +kernel

theorem step9786 : Forces 13 101 7 [3,5,0,0,1,0,4,0,6,0,0,2] [] Required := by
  refine priced 10001 [(667,p 0xcb262925ca41c992628f34518828c2),(666,p 0xcb262924c941c78e628b2c318818c2),(1334,p 0x5ad6)] ?_
  decide +kernel

theorem step9787 : Forces 13 101 7 [3,5,0,0,1,0,4,0,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b51964a41c890628f2c518828c2),(834,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step9788 : Forces 13 101 7 [3,5,0,0,1,0,4,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step3839 : Forces 13 101 6 [3,5,0,0,1,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9782⟩, step9783⟩, True.intro⟩, step9784⟩, True.intro⟩, step9785⟩, step9786⟩, step9787⟩, step9788⟩, True.intro⟩
  decide +kernel

theorem step3840 : Forces 13 101 6 [3,0,5,0,1,0,4,0,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x196554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step3841 : Forces 13 101 6 [3,0,0,5,1,0,4,0,0,0,0,2] [] Required := by
  refine priced 10002 [(105,p 0x1965964b41c99062883106962882),(316,p 0x196595ca41c89062883106962882),(316,p 0x196595ca41c89062883105962882),(316,p 0x1965954941c89062873105962882),(52,p 0x1965544841c78e628731048a1082),(737,p 0x65525290a1082)] ?_
  decide +kernel

theorem step3842 : Forces 13 101 6 [3,0,0,0,1,5,4,0,0,0,0,2] [] Required := by
  refine priced 10007 [(117,p 0x1965964c41c620c31052a79e3882),(315,p 0x196595ca41c520c29051e79e3882),(178,p 0x65965321071e38e1882),(102,p 0x65955321071638e1882),(734,p 0x6594d321071638e1882),(101,p 0x1965321081638e1882),(78,p 0x1965321081638a1082),(101,p 0x175494a438a1082)] ?_
  decide +kernel

theorem step3843 : Forces 13 101 6 [3,0,0,0,1,0,4,5,0,0,0,2] [] Required := by
  refine priced 9999 [(96,p 0x19659312818939524c52289e3882),(577,p 0x19659312818939324c5227962882),(48,p 0x19655292814939120c51e5962882),(48,p 0x19655252812939120c5165922082),(1106,p 0x64a52838a1082),(240,p 0x5ca52838a1082),(433,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3844 : Forces 13 101 6 [3,0,0,0,1,0,4,0,5,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x1964c524c96839324c51e79e3082),(294,p 0x1964c524c96839324c51e6962882),(588,p 0x1964c524992838f1cc51658e1882),(1177,p 0xb5ac1084)] ?_
  decide +kernel

theorem step3845 : Forces 13 101 6 [3,0,0,0,1,0,4,0,0,5,0,2] [] Required := by
  refine priced 25 [(1,p 0x19316a32c96839120c51e6962882),(1,p 0x19316a32b94839120c51e5962882),(1,p 0x19316a2e990838f1cc51638e1882),(1,p 0x19316a26890838f1cc51638e1882)] ?_
  decide +kernel

theorem step9789 : Forces 13 101 7 [3,0,0,0,1,0,4,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step48439 : Forces 13 101 9 [3,6,0,0,1,0,4,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164967 : Forces 13 101 11 [3,6,8,0,1,0,4,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step164968 : Forces 13 101 11 [3,6,8,10,1,0,4,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step164969 : Forces 13 101 11 [3,6,8,0,1,10,4,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step164970 : Forces 13 101 11 [3,6,8,0,1,0,4,10,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step252173 : Forces 13 101 12 [3,6,8,0,1,0,4,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252174 : Forces 13 101 12 [3,6,8,11,1,0,4,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252175 : Forces 13 101 12 [3,6,8,0,1,11,4,0,10,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a499290712830941478e41862083102),(667,p 0xc94a4932107162906),(1333,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step348394 : Forces 13 101 13 [3,6,8,0,1,0,4,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step348395 : Forces 13 101 13 [3,6,8,12,1,0,4,11,10,0,5,2] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step348396 : Forces 13 101 13 [3,6,8,0,1,12,4,11,10,0,5,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step348397 : Forces 13 101 13 [3,6,8,0,1,0,4,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step252176 : Forces 13 101 12 [3,6,8,0,1,0,4,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step348394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348395⟩, True.intro⟩, step348396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252177 : Forces 13 101 12 [3,6,8,0,1,0,4,0,10,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step164971 : Forces 13 101 11 [3,6,8,0,1,0,4,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step252173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252174⟩, True.intro⟩, step252175⟩, True.intro⟩, step252176⟩, True.intro⟩, step252177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164972 : Forces 13 101 11 [3,6,8,0,1,0,4,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98893 : Forces 13 101 10 [3,6,8,0,1,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step164967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164968⟩, True.intro⟩, step164969⟩, True.intro⟩, step164970⟩, step164971⟩, step164972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48440 : Forces 13 101 9 [3,6,8,0,1,0,4,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step98893
  decide +kernel

theorem step48441 : Forces 13 101 9 [3,6,0,8,1,0,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 3 5 9 ?_
  decide +kernel

theorem step48442 : Forces 13 101 9 [3,6,0,0,1,8,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step164973 : Forces 13 101 11 [3,6,0,0,1,0,4,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252178 : Forces 13 101 12 [3,6,10,0,1,0,4,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252179 : Forces 13 101 12 [3,6,10,11,1,0,4,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step252180 : Forces 13 101 12 [3,6,10,0,1,11,4,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step252181 : Forces 13 101 12 [3,6,10,0,1,0,4,8,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252182 : Forces 13 101 12 [3,6,10,0,1,0,4,8,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step164974 : Forces 13 101 11 [3,6,10,0,1,0,4,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step252178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252179⟩, True.intro⟩, step252180⟩, True.intro⟩, True.intro⟩, step252181⟩, step252182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164975 : Forces 13 101 11 [3,6,0,10,1,0,4,8,0,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step164976 : Forces 13 101 11 [3,6,0,0,1,10,4,8,0,0,5,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164977 : Forces 13 101 11 [3,6,0,0,1,0,4,8,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step252183 : Forces 13 101 12 [3,6,0,0,1,0,4,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252184 : Forces 13 101 12 [3,6,11,0,1,0,4,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step252185 : Forces 13 101 12 [3,6,0,11,1,0,4,8,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step252186 : Forces 13 101 12 [3,6,0,0,1,11,4,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step252187 : Forces 13 101 12 [3,6,0,0,1,0,4,8,11,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164978 : Forces 13 101 11 [3,6,0,0,1,0,4,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step252183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252184⟩, step252185⟩, True.intro⟩, step252186⟩, True.intro⟩, True.intro⟩, step252187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98894 : Forces 13 101 10 [3,6,0,0,1,0,4,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step164973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164974⟩, step164975⟩, True.intro⟩, step164976⟩, True.intro⟩, True.intro⟩, step164977⟩, step164978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48443 : Forces 13 101 9 [3,6,0,0,1,0,4,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step98894
  decide +kernel

theorem step164979 : Forces 13 101 11 [3,6,0,0,1,0,4,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252188 : Forces 13 101 12 [3,6,10,0,1,0,4,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252189 : Forces 13 101 12 [3,6,10,11,1,0,4,0,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step252190 : Forces 13 101 12 [3,6,10,0,1,11,4,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step252191 : Forces 13 101 12 [3,6,10,0,1,0,4,11,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252192 : Forces 13 101 12 [3,6,10,0,1,0,4,0,8,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step164980 : Forces 13 101 11 [3,6,10,0,1,0,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step252188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252189⟩, True.intro⟩, step252190⟩, True.intro⟩, step252191⟩, True.intro⟩, step252192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164981 : Forces 13 101 11 [3,6,0,10,1,0,4,0,8,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x193149325a0e4c9314418834518828c2),(714,p 0x1931492a4a0e44831439882c518828c2),(1072,p 0x5294)] ?_
  decide +kernel

theorem step164982 : Forces 13 101 11 [3,6,0,0,1,10,4,0,8,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x19314932620e25061282913c718838c2),(67,p 0x193149264a0e210610828f34518828c2),(267,p 0x193149264a0e210610828f2c318818c2),(1000,p 0x64a524990838b1c318818c2)] ?_
  decide +kernel

theorem step164983 : Forces 13 101 11 [3,6,0,0,1,0,4,10,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step164984 : Forces 13 101 11 [3,6,0,0,1,0,4,0,8,10,5,2] [] Required := by
  refine priced 10000 [(588,p 0x64a41c890628f2c518828c2),(588,p 0x4c941c78e628d2c318818c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98895 : Forces 13 101 10 [3,6,0,0,1,0,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step164979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164980⟩, step164981⟩, True.intro⟩, step164982⟩, True.intro⟩, step164983⟩, True.intro⟩, step164984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48444 : Forces 13 101 9 [3,6,0,0,1,0,4,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step98895
  decide +kernel

theorem step48445 : Forces 13 101 9 [3,6,0,0,1,0,4,0,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1964a41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21203 : Forces 13 101 8 [3,6,0,0,1,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step48439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48440⟩, step48441⟩, True.intro⟩, step48442⟩, True.intro⟩, step48443⟩, step48444⟩, step48445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9790 : Forces 13 101 7 [3,6,0,0,1,0,4,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21203
  decide +kernel

theorem step48446 : Forces 13 101 9 [3,0,6,0,1,0,4,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step98896 : Forces 13 101 10 [3,8,6,0,1,0,4,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step98897 : Forces 13 101 10 [3,8,6,9,1,0,4,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step98898 : Forces 13 101 10 [3,8,6,0,1,9,4,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 7 14 ?_
  decide +kernel

theorem step164985 : Forces 13 101 11 [3,8,6,0,1,0,4,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step164986 : Forces 13 101 11 [3,8,6,10,1,0,4,9,0,0,5,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step164987 : Forces 13 101 11 [3,8,6,0,1,10,4,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step164988 : Forces 13 101 11 [3,8,6,0,1,0,4,9,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step164989 : Forces 13 101 11 [3,8,6,0,1,0,4,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98899 : Forces 13 101 10 [3,8,6,0,1,0,4,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step164985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164986⟩, True.intro⟩, step164987⟩, True.intro⟩, True.intro⟩, step164988⟩, step164989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98900 : Forces 13 101 10 [3,8,6,0,1,0,4,0,9,0,5,2] [] Required := by
  refine priced 10001 [(476,p 0x193149325a0e4c931478e41862082902),(953,p 0x64b524992838f1cc5162906)] ?_
  decide +kernel

theorem step98901 : Forces 13 101 10 [3,8,6,0,1,0,4,0,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step48447 : Forces 13 101 9 [3,8,6,0,1,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98897⟩, True.intro⟩, step98898⟩, True.intro⟩, step98899⟩, step98900⟩, step98901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48448 : Forces 13 101 9 [3,0,6,8,1,0,4,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48449 : Forces 13 101 9 [3,0,6,0,1,8,4,0,0,0,5,2] [] Required := by
  refine priced 10000 [(510,p 0x32cb2520e250612828f1c831a3082),(204,p 0x19653210710830b14830e1882),(204,p 0xcb2990838910830e1882),(817,p 0xca6990838910830e1882)] ?_
  decide +kernel

theorem step48450 : Forces 13 101 9 [3,0,6,0,1,0,4,8,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32c98940c49c992628f1c83162882),(2,p 0x195494a078e628b14830e1882)] ?_
  decide +kernel

theorem step48451 : Forces 13 101 9 [3,0,6,0,1,0,4,0,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48452 : Forces 13 101 9 [3,0,6,0,1,0,4,0,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step21204 : Forces 13 101 8 [3,0,6,0,1,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step48446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48447⟩, True.intro⟩, step48448⟩, True.intro⟩, step48449⟩, True.intro⟩, step48450⟩, step48451⟩, step48452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9791 : Forces 13 101 7 [3,0,6,0,1,0,4,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21204
  decide +kernel

theorem step9792 : Forces 13 101 7 [3,0,0,6,1,0,4,0,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9793 : Forces 13 101 7 [3,0,0,0,1,6,4,0,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9794 : Forces 13 101 7 [3,0,0,0,1,0,4,6,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x659312818939324c52279a2882),(1429,p 0xa52838a1082),(714,p 0x1084)] ?_
  decide +kernel

theorem step9795 : Forces 13 101 7 [3,0,0,0,1,0,4,0,6,0,5,2] [] Required := by
  refine priced 9998 [(588,p 0x64c524c96839324c51e7962882),(588,p 0x64c524992838f1cc51a58e1882),(589,p 0x38a1082),(1764,p 0x1084)] ?_
  decide +kernel

theorem step9796 : Forces 13 101 7 [3,0,0,0,1,0,4,0,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x32c98839120c51e6962882),(1,p 0x32b94839120c51e5962882),(2,p 0x2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step3846 : Forces 13 101 6 [3,0,0,0,1,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9790⟩, step9791⟩, step9792⟩, True.intro⟩, step9793⟩, True.intro⟩, step9794⟩, step9795⟩, step9796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1297 : Forces 13 101 5 [3,0,0,0,1,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3839⟩, step3840⟩, step3841⟩, True.intro⟩, step3842⟩, True.intro⟩, step3843⟩, step3844⟩, step3845⟩, step3846⟩, True.intro⟩
  decide +kernel

end Pure13L101
