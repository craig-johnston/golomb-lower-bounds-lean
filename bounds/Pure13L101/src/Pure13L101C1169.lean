import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36213 : Forces 13 101 9 [1,5,0,0,3,0,0,0,4,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step76674 : Forces 13 101 10 [1,5,8,0,3,0,0,0,4,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831478a41852082902),(1,p 0x64c5a862d24d344731468841842082102),(1,p 0x3262d44d13c63142908)] ?_
  decide +kernel

theorem step76675 : Forces 13 101 10 [1,5,8,9,3,0,0,0,4,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step76676 : Forces 13 101 10 [1,5,8,0,3,9,0,0,4,7,0,2] [] Required := by
  refine priced 9998 [(143,p 0x3262d4316932a94730939478e41862083102),(571,p 0x3262d4316932a92730839478c41862083102),(286,p 0x19316a2278e73073942908),(1571,p 0x316b2239ce)] ?_
  decide +kernel

theorem step136792 : Forces 13 101 11 [1,5,8,0,3,0,9,0,4,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136793 : Forces 13 101 11 [1,5,8,10,3,0,9,0,4,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136794 : Forces 13 101 11 [1,5,8,0,3,10,9,0,4,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136795 : Forces 13 101 11 [1,5,8,0,3,0,9,10,4,7,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136796 : Forces 13 101 11 [1,5,8,0,3,0,9,0,4,7,10,2] [] Required := by
  refine priced 10000 [(222,p 0x2a4a0e3c731468a41852082902),(1778,p 0xa92838f1cc5162906),(889,p 0x3463142108)] ?_
  decide +kernel

theorem step76677 : Forces 13 101 10 [1,5,8,0,3,0,9,0,4,7,0,2] [] Required := by
  refine splitGap ?_ step136792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136793⟩, True.intro⟩, step136794⟩, True.intro⟩, step136795⟩, True.intro⟩, True.intro⟩, step136796⟩, True.intro⟩
  decide +kernel

theorem step76678 : Forces 13 101 10 [1,5,8,0,3,0,0,9,4,7,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step76679 : Forces 13 101 10 [1,5,8,0,3,0,0,0,4,7,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step36214 : Forces 13 101 9 [1,5,8,0,3,0,0,0,4,7,0,2] [] Required := by
  refine splitGap ?_ step76674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76675⟩, True.intro⟩, step76676⟩, step76677⟩, step76678⟩, True.intro⟩, True.intro⟩, step76679⟩, True.intro⟩
  decide +kernel

theorem step36215 : Forces 13 101 9 [1,5,0,8,3,0,0,0,4,7,0,2] [] Required := by
  refine collision 3 5 8 10 11 ?_
  decide +kernel

theorem step36216 : Forces 13 101 9 [1,5,0,0,3,8,0,0,4,7,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step76680 : Forces 13 101 10 [1,5,0,0,3,0,8,0,4,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136797 : Forces 13 101 11 [1,5,9,0,3,0,8,0,4,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136798 : Forces 13 101 11 [1,5,9,10,3,0,8,0,4,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step306163 : Forces 13 101 13 [1,5,9,0,3,10,8,0,4,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step306164 : Forces 13 101 13 [1,5,9,12,3,10,8,0,4,7,0,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step306165 : Forces 13 101 13 [1,5,9,0,3,10,8,12,4,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step306166 : Forces 13 101 13 [1,5,9,0,3,10,8,0,4,7,12,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step213507 : Forces 13 101 12 [1,5,9,0,3,10,8,0,4,7,0,2] [] Required := by
  refine splitGap ?_ step306163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306165⟩, True.intro⟩, True.intro⟩, step306166⟩, True.intro⟩
  decide +kernel

theorem step136799 : Forces 13 101 11 [1,5,9,0,3,10,8,0,4,7,0,2] [] Required := by
  refine advance 8 10 ?_ step213507
  decide +kernel

theorem step136800 : Forces 13 101 11 [1,5,9,0,3,0,8,10,4,7,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step136801 : Forces 13 101 11 [1,5,9,0,3,0,8,0,4,7,10,2] [] Required := by
  refine priced 10000 [(222,p 0x2a4a0e3c731468a41852082902),(1778,p 0xa92838f1cc5162906),(889,p 0x3463142108)] ?_
  decide +kernel

theorem step76681 : Forces 13 101 10 [1,5,9,0,3,0,8,0,4,7,0,2] [] Required := by
  refine splitGap ?_ step136797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136798⟩, True.intro⟩, step136799⟩, True.intro⟩, step136800⟩, True.intro⟩, True.intro⟩, step136801⟩, True.intro⟩
  decide +kernel

theorem step76682 : Forces 13 101 10 [1,5,0,9,3,0,8,0,4,7,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d4316932520e44831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(1111,p 0xc5ac318c)] ?_
  decide +kernel

theorem step76683 : Forces 13 101 10 [1,5,0,0,3,9,8,0,4,7,0,2] [] Required := by
  refine priced 10004 [(556,p 0x3262d4316932520e290612828f3c618830c2),(370,p 0xc98b50c5a4990838d1c318818c2),(555,p 0xc98b50c5a4990838b1c318818c2)] ?_
  decide +kernel

theorem step76684 : Forces 13 101 10 [1,5,0,0,3,0,8,9,4,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76685 : Forces 13 101 10 [1,5,0,0,3,0,8,0,4,7,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step36217 : Forces 13 101 9 [1,5,0,0,3,0,8,0,4,7,0,2] [] Required := by
  refine splitGap ?_ step76680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76681⟩, step76682⟩, True.intro⟩, step76683⟩, True.intro⟩, step76684⟩, True.intro⟩, True.intro⟩, step76685⟩, True.intro⟩
  decide +kernel

theorem step36218 : Forces 13 101 9 [1,5,0,0,3,0,0,8,4,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step36219 : Forces 13 101 9 [1,5,0,0,3,0,0,0,4,7,8,2] [] Required := by
  refine priced 10001 [(2308,p 0x9a278c628b1c318818c2),(769,p 0x99e68c628b1c318818c2),(769,p 0x113cd18c51618c6),(769,p 0x44739c2908),(770,p 0x739c2108)] ?_
  decide +kernel

theorem step16216 : Forces 13 101 8 [1,5,0,0,3,0,0,0,4,7,0,2] [] Required := by
  refine splitGap ?_ step36213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36214⟩, step36215⟩, True.intro⟩, step36216⟩, step36217⟩, step36218⟩, True.intro⟩, True.intro⟩, step36219⟩, True.intro⟩
  decide +kernel

theorem step36220 : Forces 13 101 9 [1,5,0,0,3,0,0,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step136802 : Forces 13 101 11 [1,5,8,0,3,0,0,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step136803 : Forces 13 101 11 [1,5,8,10,3,0,0,0,4,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136804 : Forces 13 101 11 [1,5,8,0,3,10,0,0,4,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step213508 : Forces 13 101 12 [1,5,8,0,3,0,10,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213509 : Forces 13 101 12 [1,5,8,11,3,0,10,0,4,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213510 : Forces 13 101 12 [1,5,8,0,3,11,10,0,4,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step306167 : Forces 13 101 13 [1,5,8,0,3,0,10,11,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306168 : Forces 13 101 13 [1,5,8,12,3,0,10,11,4,0,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step306169 : Forces 13 101 13 [1,5,8,0,3,12,10,11,4,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step306170 : Forces 13 101 13 [1,5,8,0,3,0,10,11,4,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step213511 : Forces 13 101 12 [1,5,8,0,3,0,10,11,4,0,7,2] [] Required := by
  refine splitGap ?_ step306167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306168⟩, True.intro⟩, step306169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213512 : Forces 13 101 12 [1,5,8,0,3,0,10,0,4,11,7,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458a41842082102),(1,p 0x990838f1cc5162106),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step136805 : Forces 13 101 11 [1,5,8,0,3,0,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step213508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213509⟩, True.intro⟩, step213510⟩, True.intro⟩, step213511⟩, True.intro⟩, step213512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136806 : Forces 13 101 11 [1,5,8,0,3,0,0,10,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136807 : Forces 13 101 11 [1,5,8,0,3,0,0,0,4,10,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step76686 : Forces 13 101 10 [1,5,8,0,3,0,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step136802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136803⟩, True.intro⟩, step136804⟩, step136805⟩, step136806⟩, True.intro⟩, step136807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36221 : Forces 13 101 9 [1,5,8,0,3,0,0,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76686
  decide +kernel

theorem step136808 : Forces 13 101 11 [1,5,0,8,3,0,0,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step136809 : Forces 13 101 11 [1,5,10,8,3,0,0,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step306171 : Forces 13 101 13 [1,5,0,8,3,10,0,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step306172 : Forces 13 101 13 [1,5,12,8,3,10,0,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step306173 : Forces 13 101 13 [1,5,0,8,3,10,12,0,4,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step306174 : Forces 13 101 13 [1,5,0,8,3,10,0,12,4,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step306175 : Forces 13 101 13 [1,5,0,8,3,10,0,0,4,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step213513 : Forces 13 101 12 [1,5,0,8,3,10,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306173⟩, step306174⟩, True.intro⟩, step306175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136810 : Forces 13 101 11 [1,5,0,8,3,10,0,0,4,0,7,2] [] Required := by
  refine advance 3 5 ?_ step213513
  decide +kernel

theorem step306176 : Forces 13 101 13 [1,5,0,8,3,0,10,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306177 : Forces 13 101 13 [1,5,12,8,3,0,10,0,4,0,7,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step378959 : Forces 13 101 14 [1,5,0,8,3,12,10,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378960 : Forces 13 101 14 [1,5,13,8,3,12,10,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step378961 : Forces 13 101 14 [1,5,0,8,3,12,10,13,4,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step378962 : Forces 13 101 14 [1,5,0,8,3,12,10,0,4,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step306178 : Forces 13 101 13 [1,5,0,8,3,12,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step378959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378961⟩, True.intro⟩, step378962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306179 : Forces 13 101 13 [1,5,0,8,3,0,10,12,4,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step378963 : Forces 13 101 14 [1,5,0,8,3,0,10,0,4,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378964 : Forces 13 101 14 [1,5,13,8,3,0,10,0,4,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step378965 : Forces 13 101 14 [1,5,0,8,3,13,10,0,4,12,7,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step378966 : Forces 13 101 14 [1,5,0,8,3,0,10,13,4,12,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step306180 : Forces 13 101 13 [1,5,0,8,3,0,10,0,4,12,7,2] [] Required := by
  refine splitGap ?_ step378963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378964⟩, True.intro⟩, True.intro⟩, step378965⟩, True.intro⟩, step378966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213514 : Forces 13 101 12 [1,5,0,8,3,0,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306177⟩, True.intro⟩, True.intro⟩, step306178⟩, True.intro⟩, step306179⟩, True.intro⟩, step306180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136811 : Forces 13 101 11 [1,5,0,8,3,0,10,0,4,0,7,2] [] Required := by
  refine advance 3 5 ?_ step213514
  decide +kernel

theorem step136812 : Forces 13 101 11 [1,5,0,8,3,0,0,10,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step136813 : Forces 13 101 11 [1,5,0,8,3,0,0,0,4,10,7,2] [] Required := by
  refine priced 10000 [(889,p 0x65544731439882c518828c2),(222,p 0x5533c731439882c518828c2),(889,p 0x2279a318a),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step76687 : Forces 13 101 10 [1,5,0,8,3,0,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step136808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136809⟩, True.intro⟩, True.intro⟩, step136810⟩, step136811⟩, step136812⟩, True.intro⟩, step136813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36222 : Forces 13 101 9 [1,5,0,8,3,0,0,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76687
  decide +kernel

theorem step136814 : Forces 13 101 11 [1,5,0,0,3,8,0,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step306181 : Forces 13 101 13 [1,5,10,0,3,8,0,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306182 : Forces 13 101 13 [1,5,10,12,3,8,0,0,4,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step378967 : Forces 13 101 14 [1,5,10,0,3,8,12,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378968 : Forces 13 101 14 [1,5,10,13,3,8,12,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step419397 : Forces 13 101 15 [1,5,10,0,3,8,12,13,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419398 : Forces 13 101 15 [1,5,10,14,3,8,12,13,4,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step419399 : Forces 13 101 15 [1,5,10,0,3,8,12,13,4,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step378969 : Forces 13 101 14 [1,5,10,0,3,8,12,13,4,0,7,2] [] Required := by
  refine splitGap ?_ step419397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378970 : Forces 13 101 14 [1,5,10,0,3,8,12,0,4,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step306183 : Forces 13 101 13 [1,5,10,0,3,8,12,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step378967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378969⟩, True.intro⟩, step378970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306184 : Forces 13 101 13 [1,5,10,0,3,8,0,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step306185 : Forces 13 101 13 [1,5,10,0,3,8,0,0,4,12,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step213515 : Forces 13 101 12 [1,5,10,0,3,8,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306182⟩, True.intro⟩, True.intro⟩, step306183⟩, step306184⟩, True.intro⟩, step306185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136815 : Forces 13 101 11 [1,5,10,0,3,8,0,0,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step213515
  decide +kernel

theorem step306186 : Forces 13 101 13 [1,5,0,10,3,8,0,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step306187 : Forces 13 101 13 [1,5,12,10,3,8,0,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step306188 : Forces 13 101 13 [1,5,0,10,3,8,12,0,4,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step306189 : Forces 13 101 13 [1,5,0,10,3,8,0,12,4,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step306190 : Forces 13 101 13 [1,5,0,10,3,8,0,0,4,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step213516 : Forces 13 101 12 [1,5,0,10,3,8,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306188⟩, step306189⟩, True.intro⟩, step306190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136816 : Forces 13 101 11 [1,5,0,10,3,8,0,0,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step213516
  decide +kernel

theorem step306191 : Forces 13 101 13 [1,5,0,0,3,8,10,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step306192 : Forces 13 101 13 [1,5,12,0,3,8,10,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step378971 : Forces 13 101 14 [1,5,0,12,3,8,10,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378972 : Forces 13 101 14 [1,5,13,12,3,8,10,0,4,0,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step378973 : Forces 13 101 14 [1,5,0,12,3,8,10,13,4,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step419400 : Forces 13 101 15 [1,5,0,12,3,8,10,0,4,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step419401 : Forces 13 101 15 [1,5,14,12,3,8,10,0,4,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step419402 : Forces 13 101 15 [1,5,0,12,3,8,10,14,4,13,7,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step378974 : Forces 13 101 14 [1,5,0,12,3,8,10,0,4,13,7,2] [] Required := by
  refine splitGap ?_ step419400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306193 : Forces 13 101 13 [1,5,0,12,3,8,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step378971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378973⟩, True.intro⟩, step378974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378975 : Forces 13 101 14 [1,5,0,0,3,8,10,12,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378976 : Forces 13 101 14 [1,5,13,0,3,8,10,12,4,0,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step378977 : Forces 13 101 14 [1,5,0,13,3,8,10,12,4,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step378978 : Forces 13 101 14 [1,5,0,0,3,8,10,12,4,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step306194 : Forces 13 101 13 [1,5,0,0,3,8,10,12,4,0,7,2] [] Required := by
  refine splitGap ?_ step378975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378976⟩, step378977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306195 : Forces 13 101 13 [1,5,0,0,3,8,10,0,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step213517 : Forces 13 101 12 [1,5,0,0,3,8,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306192⟩, step306193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306194⟩, True.intro⟩, step306195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136817 : Forces 13 101 11 [1,5,0,0,3,8,10,0,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step213517
  decide +kernel

theorem step306196 : Forces 13 101 13 [1,5,0,0,3,8,0,10,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step378979 : Forces 13 101 14 [1,5,12,0,3,8,0,10,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378980 : Forces 13 101 14 [1,5,12,13,3,8,0,10,4,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step439017 : Forces 13 101 16 [1,5,12,0,3,8,13,10,4,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439018 : Forces 13 101 16 [1,5,12,15,3,8,13,10,4,0,7,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step439019 : Forces 13 101 16 [1,5,12,0,3,8,13,10,4,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step419403 : Forces 13 101 15 [1,5,12,0,3,8,13,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step439017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378981 : Forces 13 101 14 [1,5,12,0,3,8,13,10,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step419403
  decide +kernel

theorem step378982 : Forces 13 101 14 [1,5,12,0,3,8,0,10,4,13,7,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step306197 : Forces 13 101 13 [1,5,12,0,3,8,0,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step378979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378980⟩, True.intro⟩, True.intro⟩, step378981⟩, True.intro⟩, True.intro⟩, step378982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306198 : Forces 13 101 13 [1,5,0,12,3,8,0,10,4,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step378983 : Forces 13 101 14 [1,5,0,0,3,8,12,10,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step439020 : Forces 13 101 16 [1,5,13,0,3,8,12,10,4,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439021 : Forces 13 101 16 [1,5,13,15,3,8,12,10,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step439022 : Forces 13 101 16 [1,5,13,0,3,8,12,10,4,15,7,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step419404 : Forces 13 101 15 [1,5,13,0,3,8,12,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step439020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378984 : Forces 13 101 14 [1,5,13,0,3,8,12,10,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step419404
  decide +kernel

theorem step378985 : Forces 13 101 14 [1,5,0,13,3,8,12,10,4,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step378986 : Forces 13 101 14 [1,5,0,0,3,8,12,10,4,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step306199 : Forces 13 101 13 [1,5,0,0,3,8,12,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step378983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378984⟩, step378985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378987 : Forces 13 101 14 [1,5,0,0,3,8,0,10,4,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378988 : Forces 13 101 14 [1,5,13,0,3,8,0,10,4,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step378989 : Forces 13 101 14 [1,5,0,13,3,8,0,10,4,12,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step378990 : Forces 13 101 14 [1,5,0,0,3,8,13,10,4,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step306200 : Forces 13 101 13 [1,5,0,0,3,8,0,10,4,12,7,2] [] Required := by
  refine splitGap ?_ step378987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378988⟩, step378989⟩, True.intro⟩, True.intro⟩, step378990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213518 : Forces 13 101 12 [1,5,0,0,3,8,0,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step306196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306197⟩, step306198⟩, True.intro⟩, True.intro⟩, step306199⟩, True.intro⟩, True.intro⟩, step306200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136818 : Forces 13 101 11 [1,5,0,0,3,8,0,10,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step213518
  decide +kernel

theorem step136819 : Forces 13 101 11 [1,5,0,0,3,8,0,0,4,10,7,2] [] Required := by
  refine priced 10000 [(2000,p 0x4d11ce60e728d1c318818c2),(1333,p 0x98e738b1c318818c2),(667,p 0x4c739c2908)] ?_
  decide +kernel

theorem step76688 : Forces 13 101 10 [1,5,0,0,3,8,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step136814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136815⟩, step136816⟩, True.intro⟩, True.intro⟩, step136817⟩, step136818⟩, True.intro⟩, step136819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36223 : Forces 13 101 9 [1,5,0,0,3,8,0,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76688
  decide +kernel

theorem step136820 : Forces 13 101 11 [1,5,0,0,3,0,8,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213519 : Forces 13 101 12 [1,5,10,0,3,0,8,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213520 : Forces 13 101 12 [1,5,10,11,3,0,8,0,4,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step306201 : Forces 13 101 13 [1,5,10,0,3,11,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306202 : Forces 13 101 13 [1,5,10,12,3,11,8,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step306203 : Forces 13 101 13 [1,5,10,0,3,11,8,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step306204 : Forces 13 101 13 [1,5,10,0,3,11,8,0,4,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step213521 : Forces 13 101 12 [1,5,10,0,3,11,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306203⟩, True.intro⟩, step306204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213522 : Forces 13 101 12 [1,5,10,0,3,0,8,11,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step213523 : Forces 13 101 12 [1,5,10,0,3,0,8,0,4,11,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step136821 : Forces 13 101 11 [1,5,10,0,3,0,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step213519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213520⟩, True.intro⟩, step213521⟩, True.intro⟩, step213522⟩, True.intro⟩, step213523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213524 : Forces 13 101 12 [1,5,0,10,3,0,8,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213525 : Forces 13 101 12 [1,5,11,10,3,0,8,0,4,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x32629264c41c99262873103186),(1,p 0x1931492a4a0e4483143988),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step306205 : Forces 13 101 13 [1,5,0,10,3,11,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306206 : Forces 13 101 13 [1,5,12,10,3,11,8,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step306207 : Forces 13 101 13 [1,5,0,10,3,11,8,12,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step306208 : Forces 13 101 13 [1,5,0,10,3,11,8,0,4,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step213526 : Forces 13 101 12 [1,5,0,10,3,11,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306207⟩, True.intro⟩, step306208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213527 : Forces 13 101 12 [1,5,0,10,3,0,8,11,4,0,7,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520528e4c9314398834518828c2),(541,p 0xc98a48c520528e4c931439882c518828c2),(270,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step306209 : Forces 13 101 13 [1,5,0,10,3,0,8,0,4,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306210 : Forces 13 101 13 [1,5,12,10,3,0,8,0,4,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step306211 : Forces 13 101 13 [1,5,0,10,3,12,8,0,4,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step306212 : Forces 13 101 13 [1,5,0,10,3,0,8,12,4,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step213528 : Forces 13 101 12 [1,5,0,10,3,0,8,0,4,11,7,2] [] Required := by
  refine splitGap ?_ step306209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306210⟩, True.intro⟩, True.intro⟩, step306211⟩, True.intro⟩, step306212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136822 : Forces 13 101 11 [1,5,0,10,3,0,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step213524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213525⟩, True.intro⟩, True.intro⟩, step213526⟩, True.intro⟩, step213527⟩, True.intro⟩, step213528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213529 : Forces 13 101 12 [1,5,0,0,3,10,8,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step306213 : Forces 13 101 13 [1,5,11,0,3,10,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306214 : Forces 13 101 13 [1,5,11,12,3,10,8,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step306215 : Forces 13 101 13 [1,5,11,0,3,10,8,12,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step306216 : Forces 13 101 13 [1,5,11,0,3,10,8,0,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step213530 : Forces 13 101 12 [1,5,11,0,3,10,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306215⟩, True.intro⟩, step306216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306217 : Forces 13 101 13 [1,5,0,11,3,10,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306218 : Forces 13 101 13 [1,5,12,11,3,10,8,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step306219 : Forces 13 101 13 [1,5,0,11,3,10,8,12,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step306220 : Forces 13 101 13 [1,5,0,11,3,10,8,0,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step213531 : Forces 13 101 12 [1,5,0,11,3,10,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step306217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306219⟩, True.intro⟩, step306220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306221 : Forces 13 101 13 [1,5,0,0,3,10,8,11,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step306222 : Forces 13 101 13 [1,5,12,0,3,10,8,11,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step306223 : Forces 13 101 13 [1,5,0,12,3,10,8,11,4,0,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step306224 : Forces 13 101 13 [1,5,0,0,3,10,8,11,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step213532 : Forces 13 101 12 [1,5,0,0,3,10,8,11,4,0,7,2] [] Required := by
  refine splitGap ?_ step306221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306222⟩, step306223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213533 : Forces 13 101 12 [1,5,0,0,3,10,8,0,4,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step136823 : Forces 13 101 11 [1,5,0,0,3,10,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step213529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213530⟩, step213531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213532⟩, True.intro⟩, step213533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136824 : Forces 13 101 11 [1,5,0,0,3,0,8,10,4,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step213534 : Forces 13 101 12 [1,5,0,0,3,0,8,0,4,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213535 : Forces 13 101 12 [1,5,11,0,3,0,8,0,4,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step213536 : Forces 13 101 12 [1,5,0,11,3,0,8,0,4,10,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step213537 : Forces 13 101 12 [1,5,0,0,3,11,8,0,4,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step213538 : Forces 13 101 12 [1,5,0,0,3,0,8,11,4,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step136825 : Forces 13 101 11 [1,5,0,0,3,0,8,0,4,10,7,2] [] Required := by
  refine splitGap ?_ step213534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213535⟩, step213536⟩, True.intro⟩, step213537⟩, True.intro⟩, step213538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76689 : Forces 13 101 10 [1,5,0,0,3,0,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step136820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136821⟩, step136822⟩, True.intro⟩, step136823⟩, True.intro⟩, step136824⟩, True.intro⟩, step136825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36224 : Forces 13 101 9 [1,5,0,0,3,0,8,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76689
  decide +kernel

theorem step36225 : Forces 13 101 9 [1,5,0,0,3,0,0,8,4,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a992628d34518828c2),(527,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step36226 : Forces 13 101 9 [1,5,0,0,3,0,0,0,4,8,7,2] [] Required := by
  refine priced 10001 [(2308,p 0x9a278c628b1c318818c2),(769,p 0x99e68c628b1c318818c2),(769,p 0x113cd18c51618c6),(769,p 0x44739c2908),(770,p 0x739c2108)] ?_
  decide +kernel

theorem step16217 : Forces 13 101 8 [1,5,0,0,3,0,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step36220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36221⟩, step36222⟩, True.intro⟩, step36223⟩, step36224⟩, step36225⟩, True.intro⟩, step36226⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
