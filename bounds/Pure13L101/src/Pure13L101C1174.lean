import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36307 : Forces 13 101 9 [1,5,0,0,3,0,0,0,7,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step76861 : Forces 13 101 10 [1,5,8,0,3,0,0,0,7,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831478a41852082902),(1,p 0x64c5a862d24d344731468841842082102),(1,p 0x3262d44d13c63142908)] ?_
  decide +kernel

theorem step76862 : Forces 13 101 10 [1,5,8,9,3,0,0,0,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step76863 : Forces 13 101 10 [1,5,8,0,3,9,0,0,7,4,0,2] [] Required := by
  refine priced 10004 [(439,p 0x3262d4316932a94730939478c41862083102),(263,p 0x3262d431692a98e730739468a41842082102),(526,p 0xc98b50c5a4aa239cc1ce5162106),(439,p 0x19316a2678e73073942908)] ?_
  decide +kernel

theorem step136939 : Forces 13 101 11 [1,5,8,0,3,0,9,0,7,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136940 : Forces 13 101 11 [1,5,8,10,3,0,9,0,7,4,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136941 : Forces 13 101 11 [1,5,8,0,3,10,9,0,7,4,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136942 : Forces 13 101 11 [1,5,8,0,3,0,9,10,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136943 : Forces 13 101 11 [1,5,8,0,3,0,9,0,7,4,10,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step76864 : Forces 13 101 10 [1,5,8,0,3,0,9,0,7,4,0,2] [] Required := by
  refine splitGap ?_ step136939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136940⟩, True.intro⟩, step136941⟩, True.intro⟩, step136942⟩, True.intro⟩, True.intro⟩, step136943⟩, True.intro⟩
  decide +kernel

theorem step76865 : Forces 13 101 10 [1,5,8,0,3,0,0,9,7,4,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step76866 : Forces 13 101 10 [1,5,8,0,3,0,0,0,7,4,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step36308 : Forces 13 101 9 [1,5,8,0,3,0,0,0,7,4,0,2] [] Required := by
  refine splitGap ?_ step76861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76862⟩, True.intro⟩, step76863⟩, step76864⟩, step76865⟩, True.intro⟩, True.intro⟩, step76866⟩, True.intro⟩
  decide +kernel

theorem step36309 : Forces 13 101 9 [1,5,0,8,3,0,0,0,7,4,0,2] [] Required := by
  refine collision 3 5 8 10 11 ?_
  decide +kernel

theorem step36310 : Forces 13 101 9 [1,5,0,0,3,8,0,0,7,4,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step76867 : Forces 13 101 10 [1,5,0,0,3,0,8,0,7,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136944 : Forces 13 101 11 [1,5,9,0,3,0,8,0,7,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136945 : Forces 13 101 11 [1,5,9,10,3,0,8,0,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step306267 : Forces 13 101 13 [1,5,9,0,3,10,8,0,7,4,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step306268 : Forces 13 101 13 [1,5,9,12,3,10,8,0,7,4,0,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step306269 : Forces 13 101 13 [1,5,9,0,3,10,8,12,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step306270 : Forces 13 101 13 [1,5,9,0,3,10,8,0,7,4,12,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step213628 : Forces 13 101 12 [1,5,9,0,3,10,8,0,7,4,0,2] [] Required := by
  refine splitGap ?_ step306267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306269⟩, True.intro⟩, True.intro⟩, step306270⟩, True.intro⟩
  decide +kernel

theorem step136946 : Forces 13 101 11 [1,5,9,0,3,10,8,0,7,4,0,2] [] Required := by
  refine advance 8 10 ?_ step213628
  decide +kernel

theorem step136947 : Forces 13 101 11 [1,5,9,0,3,0,8,10,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136948 : Forces 13 101 11 [1,5,9,0,3,0,8,0,7,4,10,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step76868 : Forces 13 101 10 [1,5,9,0,3,0,8,0,7,4,0,2] [] Required := by
  refine splitGap ?_ step136944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136945⟩, True.intro⟩, step136946⟩, True.intro⟩, step136947⟩, True.intro⟩, True.intro⟩, step136948⟩, True.intro⟩
  decide +kernel

theorem step76869 : Forces 13 101 10 [1,5,0,9,3,0,8,0,7,4,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d4316932520e44831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(1111,p 0xc5ac318c)] ?_
  decide +kernel

theorem step76870 : Forces 13 101 10 [1,5,0,0,3,9,8,0,7,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d43169325a0e290614828f3c618830c2),(1,p 0xc98b50c5a4a90838d24318818c2),(1,p 0x3262d42d6910840b1c318818c2)] ?_
  decide +kernel

theorem step76871 : Forces 13 101 10 [1,5,0,0,3,0,8,9,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step76872 : Forces 13 101 10 [1,5,0,0,3,0,8,0,7,4,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step36311 : Forces 13 101 9 [1,5,0,0,3,0,8,0,7,4,0,2] [] Required := by
  refine splitGap ?_ step76867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76868⟩, step76869⟩, True.intro⟩, step76870⟩, True.intro⟩, step76871⟩, True.intro⟩, True.intro⟩, step76872⟩, True.intro⟩
  decide +kernel

theorem step36312 : Forces 13 101 9 [1,5,0,0,3,0,0,8,7,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step36313 : Forces 13 101 9 [1,5,0,0,3,0,0,0,7,4,8,2] [] Required := by
  refine priced 10001 [(2308,p 0x9a278c628b1c318818c2),(769,p 0x99e68c628b1c318818c2),(769,p 0x113cd18c51618c6),(769,p 0x44739c2908),(770,p 0x739c2108)] ?_
  decide +kernel

theorem step16264 : Forces 13 101 8 [1,5,0,0,3,0,0,0,7,4,0,2] [] Required := by
  refine splitGap ?_ step36307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36308⟩, step36309⟩, True.intro⟩, step36310⟩, step36311⟩, step36312⟩, True.intro⟩, True.intro⟩, step36313⟩, True.intro⟩
  decide +kernel

theorem step36314 : Forces 13 101 9 [1,5,0,0,3,0,0,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step36315 : Forces 13 101 9 [1,5,8,0,3,0,0,0,0,4,7,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step36316 : Forces 13 101 9 [1,5,0,8,3,0,0,0,0,4,7,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step36317 : Forces 13 101 9 [1,5,0,0,3,8,0,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step136949 : Forces 13 101 11 [1,5,0,0,3,0,8,0,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136950 : Forces 13 101 11 [1,5,10,0,3,0,8,0,0,4,7,2] [] Required := by
  refine priced 10001 [(645,p 0xcae4a0e44731468a41852082902),(323,p 0x32990838f1cc5162106),(1613,p 0xaa2420e3c63142908),(1290,p 0x4210)] ?_
  decide +kernel

theorem step136951 : Forces 13 101 11 [1,5,0,10,3,0,8,0,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136952 : Forces 13 101 11 [1,5,0,0,3,10,8,0,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step306271 : Forces 13 101 13 [1,5,0,0,3,0,8,10,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step306272 : Forces 13 101 13 [1,5,12,0,3,0,8,10,0,4,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step419425 : Forces 13 101 15 [1,5,0,12,3,0,8,10,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419426 : Forces 13 101 15 [1,5,14,12,3,0,8,10,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0x29291a318a)] ?_
  decide +kernel

theorem step419427 : Forces 13 101 15 [1,5,0,12,3,14,8,10,0,4,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419428 : Forces 13 101 15 [1,5,0,12,3,0,8,10,14,4,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step379010 : Forces 13 101 14 [1,5,0,12,3,0,8,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step419425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419426⟩, True.intro⟩, True.intro⟩, step419427⟩, True.intro⟩, True.intro⟩, step419428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306273 : Forces 13 101 13 [1,5,0,12,3,0,8,10,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step379010
  decide +kernel

theorem step306274 : Forces 13 101 13 [1,5,0,0,3,12,8,10,0,4,7,2] [] Required := by
  refine priced 4 [(1,p 0x14948b1c318818c2),(1,p 0x29291618c6)] ?_
  decide +kernel

theorem step306275 : Forces 13 101 13 [1,5,0,0,3,0,8,10,12,4,7,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step213629 : Forces 13 101 12 [1,5,0,0,3,0,8,10,0,4,7,2] [] Required := by
  refine splitGap ?_ step306271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306272⟩, step306273⟩, True.intro⟩, step306274⟩, True.intro⟩, True.intro⟩, step306275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136953 : Forces 13 101 11 [1,5,0,0,3,0,8,10,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step213629
  decide +kernel

theorem step136954 : Forces 13 101 11 [1,5,0,0,3,0,8,0,10,4,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76873 : Forces 13 101 10 [1,5,0,0,3,0,8,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step136949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136950⟩, step136951⟩, True.intro⟩, step136952⟩, True.intro⟩, step136953⟩, step136954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36318 : Forces 13 101 9 [1,5,0,0,3,0,8,0,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step76873
  decide +kernel

theorem step136955 : Forces 13 101 11 [1,5,0,0,3,0,0,8,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step136956 : Forces 13 101 11 [1,5,10,0,3,0,0,8,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0x1494913463142908)] ?_
  decide +kernel

theorem step136957 : Forces 13 101 11 [1,5,0,10,3,0,0,8,0,4,7,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136958 : Forces 13 101 11 [1,5,0,0,3,10,0,8,0,4,7,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step306276 : Forces 13 101 13 [1,5,0,0,3,0,10,8,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step306277 : Forces 13 101 13 [1,5,12,0,3,0,10,8,0,4,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step419429 : Forces 13 101 15 [1,5,0,12,3,0,10,8,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419430 : Forces 13 101 15 [1,5,14,12,3,0,10,8,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0x29291a318a)] ?_
  decide +kernel

theorem step419431 : Forces 13 101 15 [1,5,0,12,3,14,10,8,0,4,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419432 : Forces 13 101 15 [1,5,0,12,3,0,10,8,14,4,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step379011 : Forces 13 101 14 [1,5,0,12,3,0,10,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step419429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419430⟩, True.intro⟩, True.intro⟩, step419431⟩, True.intro⟩, True.intro⟩, step419432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306278 : Forces 13 101 13 [1,5,0,12,3,0,10,8,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step379011
  decide +kernel

theorem step419433 : Forces 13 101 15 [1,5,0,0,3,12,10,8,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step419434 : Forces 13 101 15 [1,5,14,0,3,12,10,8,0,4,7,2] [] Required := by
  refine priced 4 [(1,p 0x5494a02908),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step419435 : Forces 13 101 15 [1,5,0,14,3,12,10,8,0,4,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419436 : Forces 13 101 15 [1,5,0,0,3,12,10,8,14,4,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step379012 : Forces 13 101 14 [1,5,0,0,3,12,10,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step419433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419434⟩, step419435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306279 : Forces 13 101 13 [1,5,0,0,3,12,10,8,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step379012
  decide +kernel

theorem step306280 : Forces 13 101 13 [1,5,0,0,3,0,10,8,12,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step213630 : Forces 13 101 12 [1,5,0,0,3,0,10,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step306276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306277⟩, step306278⟩, True.intro⟩, step306279⟩, True.intro⟩, True.intro⟩, step306280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136959 : Forces 13 101 11 [1,5,0,0,3,0,10,8,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step213630
  decide +kernel

theorem step136960 : Forces 13 101 11 [1,5,0,0,3,0,0,8,10,4,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step76874 : Forces 13 101 10 [1,5,0,0,3,0,0,8,0,4,7,2] [] Required := by
  refine splitGap ?_ step136955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136956⟩, step136957⟩, True.intro⟩, step136958⟩, step136959⟩, True.intro⟩, step136960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36319 : Forces 13 101 9 [1,5,0,0,3,0,0,8,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step76874
  decide +kernel

theorem step36320 : Forces 13 101 9 [1,5,0,0,3,0,0,0,8,4,7,2] [] Required := by
  refine priced 10001 [(2308,p 0x9a278c628b1c318818c2),(769,p 0x99e68c628b1c318818c2),(769,p 0x113cd18c51618c6),(769,p 0x44739c2908),(770,p 0x739c2108)] ?_
  decide +kernel

theorem step16265 : Forces 13 101 8 [1,5,0,0,3,0,0,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step36314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36315⟩, step36316⟩, True.intro⟩, step36317⟩, step36318⟩, step36319⟩, step36320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
