import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2596 : Forces 13 101 6 [1,0,0,0,3,0,0,0,4,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994d320c51e5962882),(1,p 0x64c62cc98a4934d11cc51a4922082),(1,p 0x19318b18a51344f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2597 : Forces 13 101 6 [1,5,0,0,3,0,0,0,4,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524cb2992628f34618830c2),(123,p 0x32631664c524ca6992628f34618830c2),(247,p 0x32631664c524ca6992628f34518828c2),(618,p 0x32631664c5249a678e628b2c318818c2),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2598 : Forces 13 101 6 [1,0,5,0,3,0,0,0,4,0,2,0] [] Required := by
  refine priced 10000 [(128,p 0x32631664c524cae992628f1c831a3082),(534,p 0x32631664c524ca6990628d1883162882),(706,p 0x32631664b5249a678e628b14830e1882),(42,p 0xc98c59729492689e398a10840e1882),(43,p 0x64c62cb94a4913cd18c50e1882),(321,p 0xc98c58f18c60e1882)] ?_
  decide +kernel

theorem step2599 : Forces 13 101 6 [1,0,0,5,3,0,0,0,4,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524cb2992628731069a3082),(123,p 0x32631664c524ca6992628731069a3082),(247,p 0x32631664c524ca699262873106962882),(618,p 0x19318b3262924d33c731458e1882),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2600 : Forces 13 101 6 [1,0,0,0,3,5,0,0,4,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524cb249cc24e51e69a3082),(123,p 0x32631664c524ca649cc24e51e69a3082),(247,p 0x32631664c524ca649cc24e51e6962882),(618,p 0x32631664c5249a639cc1ce51658e1882),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2601 : Forces 13 101 6 [1,0,0,0,3,0,5,0,4,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524c98839324c51e69a3082),(123,p 0x32631664c524c92839324c51e69a3082),(247,p 0x32631664c524c92839324c51e6962882),(618,p 0x32631664c524992838f1cc51658e1882),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2602 : Forces 13 101 6 [1,0,0,0,3,0,0,5,4,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524629065324c51e69a3082),(123,p 0x32631664c52462904d324c51e69a3082),(247,p 0x32631664c52462904d324c51e6962882),(618,p 0x19318b3262924cf1cc51658e1882),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2603 : Forces 13 101 6 [1,0,0,0,3,0,0,0,4,5,2,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994d320c51e5962882),(1,p 0x326316318a18c4934d11cc51a4922082),(1,p 0x19318b18c51344f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6524 : Forces 13 101 7 [1,0,0,0,3,0,0,0,4,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step6525 : Forces 13 101 7 [1,6,0,0,3,0,0,0,4,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6526 : Forces 13 101 7 [1,0,6,0,3,0,0,0,4,0,2,5] [] Required := by
  refine priced 10000 [(139,p 0x64c524caa992628f1883162882),(69,p 0x64c524caa992628d1883162882),(139,p 0x64c524ca6992628d1883162882),(417,p 0x64c524ba6990628d1883162882),(555,p 0x64c5249a678e628b14830e1882),(417,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step6527 : Forces 13 101 7 [1,0,0,6,3,0,0,0,4,0,2,5] [] Required := by
  refine priced 20 [(2,p 0x64c524caa98e62873106962882),(1,p 0x3cd18c50a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step6528 : Forces 13 101 7 [1,0,0,0,3,6,0,0,4,0,2,5] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e6962882),(666,p 0x64c5249a639cc1ce51a48e1882),(667,p 0x38a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6529 : Forces 13 101 7 [1,0,0,0,3,0,6,0,4,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x64c524c94839324c51e6962882),(1,p 0x64c524992838f1cc51a58e1882),(1,p 0x38a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step6530 : Forces 13 101 7 [1,0,0,0,3,0,0,6,4,0,2,5] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d324c51a6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step6531 : Forces 13 101 7 [1,0,0,0,3,0,0,0,4,6,2,5] [] Required := by
  refine priced 18 [(1,p 0x194d320c51e5962882),(1,p 0x134d11cc51a4922082),(1,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step2604 : Forces 13 101 6 [1,0,0,0,3,0,0,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step6524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6525⟩, step6526⟩, step6527⟩, True.intro⟩, step6528⟩, step6529⟩, step6530⟩, True.intro⟩, step6531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step855 : Forces 13 101 5 [1,0,0,0,3,0,0,0,4,0,2,0] [] Required := by
  refine splitGap ?_ step2596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2597⟩, step2598⟩, step2599⟩, True.intro⟩, step2600⟩, step2601⟩, step2602⟩, True.intro⟩, step2603⟩, True.intro⟩, step2604⟩
  decide +kernel

theorem step856 : Forces 13 101 5 [1,0,0,0,3,0,0,0,0,4,2,0] [] Required := by
  refine priced 9998 [(563,p 0x64c62c631465955120c51e6962882),(188,p 0x64c62c631465955120c51e5962882),(47,p 0x64c62c63145d344f1cc51a38e1882),(610,p 0x64c62c631455344f1cc51638e1882),(47,p 0x64c62c631455144f1cc51638e1882),(141,p 0x64c62c631455144d18c51638e1882),(47,p 0x64c62c63145513cd18c51638e1882),(94,p 0x326316318a2279a318a10840a1082),(117,p 0x318c0a1082)] ?_
  decide +kernel

theorem step2605 : Forces 13 101 6 [1,0,0,0,3,0,0,0,0,0,2,4] [5] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

theorem step2606 : Forces 13 101 6 [1,5,0,0,3,0,0,0,0,0,2,4] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step13697 : Forces 13 101 8 [1,0,5,0,3,0,0,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step63356 : Forces 13 101 10 [1,7,5,0,3,0,0,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step63357 : Forces 13 101 10 [1,7,5,9,3,0,0,0,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step63358 : Forces 13 101 10 [1,7,5,0,3,9,0,0,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step117115 : Forces 13 101 11 [1,7,5,0,3,0,9,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117116 : Forces 13 101 11 [1,7,5,10,3,0,9,0,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step117117 : Forces 13 101 11 [1,7,5,0,3,10,9,0,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step186803 : Forces 13 101 12 [1,7,5,0,3,0,9,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186804 : Forces 13 101 12 [1,7,5,11,3,0,9,10,0,0,2,4] [] Required := by
  refine collision 2 5 6 8 19 ?_
  decide +kernel

theorem step186805 : Forces 13 101 12 [1,7,5,0,3,11,9,10,0,0,2,4] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162906),(1666,p 0x194c94a02908),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step409920 : Forces 13 101 15 [1,7,5,0,3,0,9,10,11,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409921 : Forces 13 101 15 [1,7,5,14,3,0,9,10,11,0,2,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step434773 : Forces 13 101 16 [1,7,5,0,3,14,9,10,11,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434774 : Forces 13 101 16 [1,7,5,15,3,14,9,10,11,0,2,4] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step434775 : Forces 13 101 16 [1,7,5,0,3,14,9,10,11,15,2,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step409922 : Forces 13 101 15 [1,7,5,0,3,14,9,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step434773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434776 : Forces 13 101 16 [1,7,5,0,3,0,9,10,11,14,2,4] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step434777 : Forces 13 101 16 [1,7,5,15,3,0,9,10,11,14,2,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step434778 : Forces 13 101 16 [1,7,5,0,3,15,9,10,11,14,2,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step409923 : Forces 13 101 15 [1,7,5,0,3,0,9,10,11,14,2,4] [] Required := by
  refine splitGap ?_ step434776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434777⟩, True.intro⟩, step434778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361044 : Forces 13 101 14 [1,7,5,0,3,0,9,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step409920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409921⟩, True.intro⟩, step409922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275154 : Forces 13 101 13 [1,7,5,0,3,0,9,10,11,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361044
  decide +kernel

theorem step186806 : Forces 13 101 12 [1,7,5,0,3,0,9,10,11,0,2,4] [] Required := by
  refine advance 1 3 ?_ step275154
  decide +kernel

theorem step186807 : Forces 13 101 12 [1,7,5,0,3,0,9,10,0,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step117118 : Forces 13 101 11 [1,7,5,0,3,0,9,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step186803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186804⟩, True.intro⟩, step186805⟩, True.intro⟩, True.intro⟩, step186806⟩, step186807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186808 : Forces 13 101 12 [1,7,5,0,3,0,9,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186809 : Forces 13 101 12 [1,7,5,11,3,0,9,0,10,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step186810 : Forces 13 101 12 [1,7,5,0,3,11,9,0,10,0,2,4] [] Required := by
  refine priced 9999 [(833,p 0x64c524992838841868a41852082902),(2500,p 0x16a5084202108),(3334,p 0x4210)] ?_
  decide +kernel

theorem step409924 : Forces 13 101 15 [1,7,5,0,3,0,9,11,10,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409925 : Forces 13 101 15 [1,7,5,14,3,0,9,11,10,0,2,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step434779 : Forces 13 101 16 [1,7,5,0,3,14,9,11,10,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434780 : Forces 13 101 16 [1,7,5,15,3,14,9,11,10,0,2,4] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step434781 : Forces 13 101 16 [1,7,5,0,3,14,9,11,10,15,2,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step409926 : Forces 13 101 15 [1,7,5,0,3,14,9,11,10,0,2,4] [] Required := by
  refine splitGap ?_ step434779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409927 : Forces 13 101 15 [1,7,5,0,3,0,9,11,10,14,2,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step361045 : Forces 13 101 14 [1,7,5,0,3,0,9,11,10,0,2,4] [] Required := by
  refine splitGap ?_ step409924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409925⟩, True.intro⟩, step409926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275155 : Forces 13 101 13 [1,7,5,0,3,0,9,11,10,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361045
  decide +kernel

theorem step186811 : Forces 13 101 12 [1,7,5,0,3,0,9,11,10,0,2,4] [] Required := by
  refine advance 1 3 ?_ step275155
  decide +kernel

theorem step186812 : Forces 13 101 12 [1,7,5,0,3,0,9,0,10,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step117119 : Forces 13 101 11 [1,7,5,0,3,0,9,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step186808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186809⟩, True.intro⟩, step186810⟩, True.intro⟩, step186811⟩, True.intro⟩, step186812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117120 : Forces 13 101 11 [1,7,5,0,3,0,9,0,0,10,2,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step63359 : Forces 13 101 10 [1,7,5,0,3,0,9,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117116⟩, True.intro⟩, step117117⟩, True.intro⟩, step117118⟩, step117119⟩, step117120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117121 : Forces 13 101 11 [1,7,5,0,3,0,0,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117122 : Forces 13 101 11 [1,7,5,10,3,0,0,9,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step117123 : Forces 13 101 11 [1,7,5,0,3,10,0,9,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step186813 : Forces 13 101 12 [1,7,5,0,3,0,10,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186814 : Forces 13 101 12 [1,7,5,11,3,0,10,9,0,0,2,4] [] Required := by
  refine collision 2 5 6 8 19 ?_
  decide +kernel

theorem step186815 : Forces 13 101 12 [1,7,5,0,3,11,10,9,0,0,2,4] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162906),(1666,p 0x194c94a02908),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step409928 : Forces 13 101 15 [1,7,5,0,3,0,10,9,11,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409929 : Forces 13 101 15 [1,7,5,14,3,0,10,9,11,0,2,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step434782 : Forces 13 101 16 [1,7,5,0,3,14,10,9,11,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434783 : Forces 13 101 16 [1,7,5,15,3,14,10,9,11,0,2,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step434784 : Forces 13 101 16 [1,7,5,0,3,14,10,9,11,15,2,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409930 : Forces 13 101 15 [1,7,5,0,3,14,10,9,11,0,2,4] [] Required := by
  refine splitGap ?_ step434782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409931 : Forces 13 101 15 [1,7,5,0,3,0,10,9,11,14,2,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step361046 : Forces 13 101 14 [1,7,5,0,3,0,10,9,11,0,2,4] [] Required := by
  refine splitGap ?_ step409928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409929⟩, True.intro⟩, step409930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275156 : Forces 13 101 13 [1,7,5,0,3,0,10,9,11,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361046
  decide +kernel

theorem step186816 : Forces 13 101 12 [1,7,5,0,3,0,10,9,11,0,2,4] [] Required := by
  refine advance 1 3 ?_ step275156
  decide +kernel

theorem step186817 : Forces 13 101 12 [1,7,5,0,3,0,10,9,0,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step117124 : Forces 13 101 11 [1,7,5,0,3,0,10,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step186813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186814⟩, True.intro⟩, step186815⟩, True.intro⟩, True.intro⟩, step186816⟩, step186817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186818 : Forces 13 101 12 [1,7,5,0,3,0,0,9,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step186819 : Forces 13 101 12 [1,7,5,11,3,0,0,9,10,0,2,4] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step186820 : Forces 13 101 12 [1,7,5,0,3,11,0,9,10,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48b520990730839468a41852082902),(1,p 0x16a50739c2108),(2,p 0x39ce)] ?_
  decide +kernel

theorem step409932 : Forces 13 101 15 [1,7,5,0,3,0,11,9,10,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409933 : Forces 13 101 15 [1,7,5,14,3,0,11,9,10,0,2,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step434785 : Forces 13 101 16 [1,7,5,0,3,14,11,9,10,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434786 : Forces 13 101 16 [1,7,5,15,3,14,11,9,10,0,2,4] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step434787 : Forces 13 101 16 [1,7,5,0,3,14,11,9,10,15,2,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409934 : Forces 13 101 15 [1,7,5,0,3,14,11,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step434785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409935 : Forces 13 101 15 [1,7,5,0,3,0,11,9,10,14,2,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step361047 : Forces 13 101 14 [1,7,5,0,3,0,11,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step409932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409933⟩, True.intro⟩, step409934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275157 : Forces 13 101 13 [1,7,5,0,3,0,11,9,10,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361047
  decide +kernel

theorem step186821 : Forces 13 101 12 [1,7,5,0,3,0,11,9,10,0,2,4] [] Required := by
  refine advance 1 3 ?_ step275157
  decide +kernel

theorem step186822 : Forces 13 101 12 [1,7,5,0,3,0,0,9,10,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step117125 : Forces 13 101 11 [1,7,5,0,3,0,0,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step186818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186819⟩, True.intro⟩, step186820⟩, step186821⟩, True.intro⟩, True.intro⟩, step186822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117126 : Forces 13 101 11 [1,7,5,0,3,0,0,9,0,10,2,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step63360 : Forces 13 101 10 [1,7,5,0,3,0,0,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step117121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117122⟩, True.intro⟩, step117123⟩, step117124⟩, True.intro⟩, step117125⟩, step117126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117127 : Forces 13 101 11 [1,7,5,0,3,0,0,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step117128 : Forces 13 101 11 [1,7,5,10,3,0,0,0,9,0,2,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step117129 : Forces 13 101 11 [1,7,5,0,3,10,0,0,9,0,2,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step186823 : Forces 13 101 12 [1,7,5,0,3,0,10,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186824 : Forces 13 101 12 [1,7,5,11,3,0,10,0,9,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step186825 : Forces 13 101 12 [1,7,5,0,3,11,10,0,9,0,2,4] [] Required := by
  refine priced 9999 [(833,p 0x64c524992838841868a41852082902),(2500,p 0x16a5084202108),(3334,p 0x4210)] ?_
  decide +kernel

theorem step409936 : Forces 13 101 15 [1,7,5,0,3,0,10,11,9,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409937 : Forces 13 101 15 [1,7,5,14,3,0,10,11,9,0,2,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step434788 : Forces 13 101 16 [1,7,5,0,3,14,10,11,9,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434789 : Forces 13 101 16 [1,7,5,15,3,14,10,11,9,0,2,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step434790 : Forces 13 101 16 [1,7,5,0,3,14,10,11,9,15,2,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step409938 : Forces 13 101 15 [1,7,5,0,3,14,10,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step434788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409939 : Forces 13 101 15 [1,7,5,0,3,0,10,11,9,14,2,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step361048 : Forces 13 101 14 [1,7,5,0,3,0,10,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step409936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409937⟩, True.intro⟩, step409938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275158 : Forces 13 101 13 [1,7,5,0,3,0,10,11,9,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361048
  decide +kernel

theorem step186826 : Forces 13 101 12 [1,7,5,0,3,0,10,11,9,0,2,4] [] Required := by
  refine advance 1 3 ?_ step275158
  decide +kernel

theorem step186827 : Forces 13 101 12 [1,7,5,0,3,0,10,0,9,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step117130 : Forces 13 101 11 [1,7,5,0,3,0,10,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step186823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186824⟩, True.intro⟩, step186825⟩, True.intro⟩, step186826⟩, True.intro⟩, step186827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186828 : Forces 13 101 12 [1,7,5,0,3,0,0,10,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step186829 : Forces 13 101 12 [1,7,5,11,3,0,0,10,9,0,2,4] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step186830 : Forces 13 101 12 [1,7,5,0,3,11,0,10,9,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48b520990730839468a41852082902),(1,p 0x16a50739c2108),(2,p 0x39ce)] ?_
  decide +kernel

theorem step409940 : Forces 13 101 15 [1,7,5,0,3,0,11,10,9,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409941 : Forces 13 101 15 [1,7,5,14,3,0,11,10,9,0,2,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step434791 : Forces 13 101 16 [1,7,5,0,3,14,11,10,9,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434792 : Forces 13 101 16 [1,7,5,15,3,14,11,10,9,0,2,4] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step434793 : Forces 13 101 16 [1,7,5,0,3,14,11,10,9,15,2,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step409942 : Forces 13 101 15 [1,7,5,0,3,14,11,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step434791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409943 : Forces 13 101 15 [1,7,5,0,3,0,11,10,9,14,2,4] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902)] ?_
  decide +kernel

theorem step361049 : Forces 13 101 14 [1,7,5,0,3,0,11,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step409940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409941⟩, True.intro⟩, step409942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275159 : Forces 13 101 13 [1,7,5,0,3,0,11,10,9,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361049
  decide +kernel

theorem step186831 : Forces 13 101 12 [1,7,5,0,3,0,11,10,9,0,2,4] [] Required := by
  refine advance 1 3 ?_ step275159
  decide +kernel

theorem step186832 : Forces 13 101 12 [1,7,5,0,3,0,0,10,9,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step117131 : Forces 13 101 11 [1,7,5,0,3,0,0,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step186828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186829⟩, True.intro⟩, step186830⟩, step186831⟩, True.intro⟩, True.intro⟩, step186832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117132 : Forces 13 101 11 [1,7,5,0,3,0,0,0,9,10,2,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step63361 : Forces 13 101 10 [1,7,5,0,3,0,0,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step117127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117128⟩, True.intro⟩, step117129⟩, step117130⟩, step117131⟩, True.intro⟩, step117132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63362 : Forces 13 101 10 [1,7,5,0,3,0,0,0,0,9,2,4] [] Required := by
  refine priced 9999 [(769,p 0x194d13c731468a41852082902),(3077,p 0x1544f3463142108)] ?_
  decide +kernel

theorem step29774 : Forces 13 101 9 [1,7,5,0,3,0,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63357⟩, True.intro⟩, step63358⟩, step63359⟩, step63360⟩, step63361⟩, step63362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13698 : Forces 13 101 8 [1,7,5,0,3,0,0,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29774
  decide +kernel

theorem step13699 : Forces 13 101 8 [1,0,5,7,3,0,0,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step29775 : Forces 13 101 9 [1,0,5,0,3,7,0,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step29776 : Forces 13 101 9 [1,8,5,0,3,7,0,0,0,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x32ca6990730739468a41852082902),(2500,p 0x5d344739c2108),(2500,p 0x9a239ce)] ?_
  decide +kernel

theorem step29777 : Forces 13 101 9 [1,0,5,8,3,7,0,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step29778 : Forces 13 101 9 [1,0,5,0,3,7,8,0,0,0,2,4] [] Required := by
  refine priced 10005 [(455,p 0x32cb2520e250612828f1c831a3082),(454,p 0x32ca64a0e210610828d14830e1882),(455,p 0xcaa990838b10830e1882),(454,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step63363 : Forces 13 101 10 [1,0,5,0,3,7,0,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63364 : Forces 13 101 10 [1,9,5,0,3,7,0,8,0,0,2,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step63365 : Forces 13 101 10 [1,0,5,9,3,7,0,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63366 : Forces 13 101 10 [1,0,5,0,3,7,9,8,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63367 : Forces 13 101 10 [1,0,5,0,3,7,0,8,9,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63368 : Forces 13 101 10 [1,0,5,0,3,7,0,8,0,9,2,4] [] Required := by
  refine priced 9999 [(283,p 0xc98941320e610728d1883162882),(283,p 0xc98941320e610728d1883122082),(1132,p 0xb92941120e60e728b14830e1882),(377,p 0x94a439ce10840e1882)] ?_
  decide +kernel

theorem step29779 : Forces 13 101 9 [1,0,5,0,3,7,0,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63364⟩, True.intro⟩, step63365⟩, True.intro⟩, True.intro⟩, step63366⟩, True.intro⟩, step63367⟩, step63368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63369 : Forces 13 101 10 [1,0,5,0,3,7,0,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step63370 : Forces 13 101 10 [1,9,5,0,3,7,0,0,8,0,2,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step63371 : Forces 13 101 10 [1,0,5,9,3,7,0,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step63372 : Forces 13 101 10 [1,0,5,0,3,7,9,0,8,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x19314932520e250612828f1c831a3082),(981,p 0x193149264a0e210610828d14830e1882),(196,p 0x64c524990838d14830e1882),(1176,p 0xa1082)] ?_
  decide +kernel

theorem step63373 : Forces 13 101 10 [1,0,5,0,3,7,0,9,8,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63374 : Forces 13 101 10 [1,0,5,0,3,7,0,0,8,9,2,4] [] Required := by
  refine priced 10002 [(536,p 0x65320e610728d18830e1882),(714,p 0x4d11ce60e728d18830e1882),(536,p 0x9a239cc14840e1882),(714,p 0x99e39cc14840e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step29780 : Forces 13 101 9 [1,0,5,0,3,7,0,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63370⟩, True.intro⟩, step63371⟩, True.intro⟩, True.intro⟩, step63372⟩, step63373⟩, True.intro⟩, step63374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29781 : Forces 13 101 9 [1,0,5,0,3,7,0,0,0,8,2,4] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step13700 : Forces 13 101 8 [1,0,5,0,3,7,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29776⟩, True.intro⟩, step29777⟩, True.intro⟩, True.intro⟩, step29778⟩, step29779⟩, step29780⟩, step29781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29782 : Forces 13 101 9 [1,0,5,0,3,0,7,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step117133 : Forces 13 101 11 [1,8,5,0,3,0,7,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117134 : Forces 13 101 11 [1,8,5,10,3,0,7,0,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step117135 : Forces 13 101 11 [1,8,5,0,3,10,7,0,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step186833 : Forces 13 101 12 [1,8,5,0,3,0,7,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186834 : Forces 13 101 12 [1,8,5,11,3,0,7,10,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186835 : Forces 13 101 12 [1,8,5,0,3,11,7,10,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275160 : Forces 13 101 13 [1,8,5,0,3,0,7,10,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275161 : Forces 13 101 13 [1,8,5,12,3,0,7,10,11,0,2,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step445403 : Forces 13 101 17 [1,8,5,0,3,12,7,10,11,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445404 : Forces 13 101 17 [1,8,5,16,3,12,7,10,11,0,2,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step445405 : Forces 13 101 17 [1,8,5,0,3,12,7,10,11,16,2,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step434794 : Forces 13 101 16 [1,8,5,0,3,12,7,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step445403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409944 : Forces 13 101 15 [1,8,5,0,3,12,7,10,11,0,2,4] [] Required := by
  refine advance 4 6 ?_ step434794
  decide +kernel

theorem step361050 : Forces 13 101 14 [1,8,5,0,3,12,7,10,11,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409944
  decide +kernel

theorem step275162 : Forces 13 101 13 [1,8,5,0,3,12,7,10,11,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361050
  decide +kernel

theorem step275163 : Forces 13 101 13 [1,8,5,0,3,0,7,10,11,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186836 : Forces 13 101 12 [1,8,5,0,3,0,7,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step275160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275161⟩, True.intro⟩, step275162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186837 : Forces 13 101 12 [1,8,5,0,3,0,7,10,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step117136 : Forces 13 101 11 [1,8,5,0,3,0,7,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step186833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186834⟩, True.intro⟩, step186835⟩, True.intro⟩, True.intro⟩, step186836⟩, step186837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186838 : Forces 13 101 12 [1,8,5,0,3,0,7,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186839 : Forces 13 101 12 [1,8,5,11,3,0,7,0,10,0,2,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186840 : Forces 13 101 12 [1,8,5,0,3,11,7,0,10,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275164 : Forces 13 101 13 [1,8,5,0,3,0,7,11,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275165 : Forces 13 101 13 [1,8,5,12,3,0,7,11,10,0,2,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step445406 : Forces 13 101 17 [1,8,5,0,3,12,7,11,10,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445407 : Forces 13 101 17 [1,8,5,16,3,12,7,11,10,0,2,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step445408 : Forces 13 101 17 [1,8,5,0,3,12,7,11,10,16,2,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step434795 : Forces 13 101 16 [1,8,5,0,3,12,7,11,10,0,2,4] [] Required := by
  refine splitGap ?_ step445406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409945 : Forces 13 101 15 [1,8,5,0,3,12,7,11,10,0,2,4] [] Required := by
  refine advance 4 6 ?_ step434795
  decide +kernel

theorem step361051 : Forces 13 101 14 [1,8,5,0,3,12,7,11,10,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409945
  decide +kernel

theorem step275166 : Forces 13 101 13 [1,8,5,0,3,12,7,11,10,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361051
  decide +kernel

theorem step275167 : Forces 13 101 13 [1,8,5,0,3,0,7,11,10,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step186841 : Forces 13 101 12 [1,8,5,0,3,0,7,11,10,0,2,4] [] Required := by
  refine splitGap ?_ step275164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275165⟩, True.intro⟩, step275166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186842 : Forces 13 101 12 [1,8,5,0,3,0,7,0,10,11,2,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117137 : Forces 13 101 11 [1,8,5,0,3,0,7,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step186838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186839⟩, True.intro⟩, step186840⟩, True.intro⟩, step186841⟩, True.intro⟩, step186842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117138 : Forces 13 101 11 [1,8,5,0,3,0,7,0,0,10,2,4] [] Required := by
  refine priced 5 [(1,p 0x2e990838f1cc5162906),(1,p 0x2689083863182108)] ?_
  decide +kernel

theorem step63375 : Forces 13 101 10 [1,8,5,0,3,0,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117134⟩, True.intro⟩, step117135⟩, True.intro⟩, step117136⟩, step117137⟩, step117138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29783 : Forces 13 101 9 [1,8,5,0,3,0,7,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63375
  decide +kernel

theorem step29784 : Forces 13 101 9 [1,0,5,8,3,0,7,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step63376 : Forces 13 101 10 [1,0,5,0,3,8,7,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step63377 : Forces 13 101 10 [1,9,5,0,3,8,7,0,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step63378 : Forces 13 101 10 [1,0,5,9,3,8,7,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step63379 : Forces 13 101 10 [1,0,5,0,3,8,7,9,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63380 : Forces 13 101 10 [1,0,5,0,3,8,7,0,9,0,2,4] [] Required := by
  refine priced 10001 [(357,p 0x193149325a0e250612828f1c831a3082),(714,p 0x193149264a0e210610828d14830e1882),(358,p 0x64b524990838b14830e1882),(1071,p 0xa1082)] ?_
  decide +kernel

theorem step63381 : Forces 13 101 10 [1,0,5,0,3,8,7,0,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step29785 : Forces 13 101 9 [1,0,5,0,3,8,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63377⟩, True.intro⟩, step63378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63379⟩, step63380⟩, step63381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63382 : Forces 13 101 10 [1,0,5,0,3,0,7,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63383 : Forces 13 101 10 [1,9,5,0,3,0,7,8,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step63384 : Forces 13 101 10 [1,0,5,9,3,0,7,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63385 : Forces 13 101 10 [1,0,5,0,3,9,7,8,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63386 : Forces 13 101 10 [1,0,5,0,3,0,7,8,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63387 : Forces 13 101 10 [1,0,5,0,3,0,7,8,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step29786 : Forces 13 101 9 [1,0,5,0,3,0,7,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63383⟩, True.intro⟩, step63384⟩, True.intro⟩, step63385⟩, True.intro⟩, True.intro⟩, step63386⟩, step63387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63388 : Forces 13 101 10 [1,0,5,0,3,0,7,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step186843 : Forces 13 101 12 [1,9,5,0,3,0,7,0,8,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186844 : Forces 13 101 12 [1,9,5,11,3,0,7,0,8,0,2,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step186845 : Forces 13 101 12 [1,9,5,0,3,11,7,0,8,0,2,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step275168 : Forces 13 101 13 [1,9,5,0,3,0,7,11,8,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275169 : Forces 13 101 13 [1,9,5,12,3,0,7,11,8,0,2,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step275170 : Forces 13 101 13 [1,9,5,0,3,12,7,11,8,0,2,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step275171 : Forces 13 101 13 [1,9,5,0,3,0,7,11,8,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step186846 : Forces 13 101 12 [1,9,5,0,3,0,7,11,8,0,2,4] [] Required := by
  refine splitGap ?_ step275168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275169⟩, True.intro⟩, step275170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186847 : Forces 13 101 12 [1,9,5,0,3,0,7,0,8,11,2,4] [] Required := by
  refine priced 9999 [(588,p 0x264a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step117139 : Forces 13 101 11 [1,9,5,0,3,0,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step186843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186844⟩, True.intro⟩, step186845⟩, True.intro⟩, step186846⟩, True.intro⟩, step186847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63389 : Forces 13 101 10 [1,9,5,0,3,0,7,0,8,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117139
  decide +kernel

theorem step63390 : Forces 13 101 10 [1,0,5,9,3,0,7,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step117140 : Forces 13 101 11 [1,0,5,0,3,9,7,0,8,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step117141 : Forces 13 101 11 [1,10,5,0,3,9,7,0,8,0,2,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step117142 : Forces 13 101 11 [1,0,5,10,3,9,7,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step117143 : Forces 13 101 11 [1,0,5,0,3,9,7,10,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step117144 : Forces 13 101 11 [1,0,5,0,3,9,7,0,8,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step63391 : Forces 13 101 10 [1,0,5,0,3,9,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step117140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117141⟩, True.intro⟩, step117142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117143⟩, True.intro⟩, step117144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63392 : Forces 13 101 10 [1,0,5,0,3,0,7,9,8,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63393 : Forces 13 101 10 [1,0,5,0,3,0,7,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step29787 : Forces 13 101 9 [1,0,5,0,3,0,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63389⟩, True.intro⟩, step63390⟩, True.intro⟩, step63391⟩, True.intro⟩, step63392⟩, True.intro⟩, step63393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29788 : Forces 13 101 9 [1,0,5,0,3,0,7,0,0,8,2,4] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step13701 : Forces 13 101 8 [1,0,5,0,3,0,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29783⟩, True.intro⟩, step29784⟩, True.intro⟩, step29785⟩, True.intro⟩, step29786⟩, step29787⟩, step29788⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
