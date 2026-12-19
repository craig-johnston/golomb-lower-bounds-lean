import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13031 : Forces 13 101 8 [1,3,0,0,0,0,0,0,2,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step13032 : Forces 13 101 8 [1,3,7,0,0,0,0,0,2,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step13033 : Forces 13 101 8 [1,3,0,7,0,0,0,0,2,0,6,5] [] Required := by
  refine priced 33 [(1,p 0x64c524baa99e39482c518828c2),(2,p 0x64c524ba699e39482c518828c2),(1,p 0x64c524ba699e394824418820c2)] ?_
  decide +kernel

theorem step28443 : Forces 13 101 9 [1,3,0,0,7,0,0,0,2,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step28444 : Forces 13 101 9 [1,3,8,0,7,0,0,0,2,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step28445 : Forces 13 101 9 [1,3,0,8,7,0,0,0,2,0,6,5] [] Required := by
  refine priced 10000 [(889,p 0x3262926534c831439882c518828c2),(222,p 0x3262925533c731439882c518828c2),(222,p 0x1529491e318c)] ?_
  decide +kernel

theorem step60893 : Forces 13 101 10 [1,3,0,0,7,8,0,0,2,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step60894 : Forces 13 101 10 [1,3,9,0,7,8,0,0,2,0,6,5] [] Required := by
  refine priced 11 [(1,p 0x1931492a992730739468a41852082902),(2,p 0xa94a4933c73982108)] ?_
  decide +kernel

theorem step60895 : Forces 13 101 10 [1,3,0,9,7,8,0,0,2,0,6,5] [] Required := by
  refine priced 10003 [(526,p 0x19314932a92730839439c834518828c2),(527,p 0x1931492e992730739439c82c518828c2),(526,p 0xa52839ce)] ?_
  decide +kernel

theorem step113510 : Forces 13 101 11 [1,3,0,0,7,8,9,0,2,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269092 : Forces 13 101 13 [1,3,10,0,7,8,9,0,2,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269093 : Forces 13 101 13 [1,3,10,12,7,8,9,0,2,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step269094 : Forces 13 101 13 [1,3,10,0,7,8,9,12,2,0,6,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269095 : Forces 13 101 13 [1,3,10,0,7,8,9,0,2,12,6,5] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step181246 : Forces 13 101 12 [1,3,10,0,7,8,9,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step269092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269094⟩, True.intro⟩, step269095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113511 : Forces 13 101 11 [1,3,10,0,7,8,9,0,2,0,6,5] [] Required := by
  refine advance 10 12 ?_ step181246
  decide +kernel

theorem step113512 : Forces 13 101 11 [1,3,0,10,7,8,9,0,2,0,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step113513 : Forces 13 101 11 [1,3,0,0,7,8,9,10,2,0,6,5] [] Required := by
  refine priced 9997 [(357,p 0x326292314814a39134618830c2),(714,p 0x19314918a40d2c418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step113514 : Forces 13 101 11 [1,3,0,0,7,8,9,0,2,10,6,5] [] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step60896 : Forces 13 101 10 [1,3,0,0,7,8,9,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step113510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113511⟩, step113512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113513⟩, True.intro⟩, step113514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60897 : Forces 13 101 10 [1,3,0,0,7,8,0,9,2,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step60898 : Forces 13 101 10 [1,3,0,0,7,8,0,0,2,9,6,5] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28446 : Forces 13 101 9 [1,3,0,0,7,8,0,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step60893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60894⟩, step60895⟩, True.intro⟩, True.intro⟩, step60896⟩, step60897⟩, True.intro⟩, step60898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60899 : Forces 13 101 10 [1,3,0,0,7,0,8,0,2,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step113515 : Forces 13 101 11 [1,3,9,0,7,0,8,0,2,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step113516 : Forces 13 101 11 [1,3,9,10,7,0,8,0,2,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step408702 : Forces 13 101 15 [1,3,9,0,7,10,8,0,2,0,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408703 : Forces 13 101 15 [1,3,9,14,7,10,8,0,2,0,6,5] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step408704 : Forces 13 101 15 [1,3,9,0,7,10,8,14,2,0,6,5] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40a51c78c41852082902),(834,p 0x54a5242108)] ?_
  decide +kernel

theorem step408705 : Forces 13 101 15 [1,3,9,0,7,10,8,0,2,14,6,5] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step358510 : Forces 13 101 14 [1,3,9,0,7,10,8,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step408702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408704⟩, True.intro⟩, step408705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269096 : Forces 13 101 13 [1,3,9,0,7,10,8,0,2,0,6,5] [] Required := by
  refine advance 0 3 ?_ step358510
  decide +kernel

theorem step181247 : Forces 13 101 12 [1,3,9,0,7,10,8,0,2,0,6,5] [] Required := by
  refine advance 1 3 ?_ step269096
  decide +kernel

theorem step113517 : Forces 13 101 11 [1,3,9,0,7,10,8,0,2,0,6,5] [] Required := by
  refine advance 10 12 ?_ step181247
  decide +kernel

theorem step113518 : Forces 13 101 11 [1,3,9,0,7,0,8,10,2,0,6,5] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step113519 : Forces 13 101 11 [1,3,9,0,7,0,8,0,2,10,6,5] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step60900 : Forces 13 101 10 [1,3,9,0,7,0,8,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step113515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113516⟩, True.intro⟩, step113517⟩, True.intro⟩, step113518⟩, True.intro⟩, step113519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60901 : Forces 13 101 10 [1,3,0,9,7,0,8,0,2,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x1931492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step113520 : Forces 13 101 11 [1,3,0,0,7,9,8,0,2,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269097 : Forces 13 101 13 [1,3,10,0,7,9,8,0,2,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269098 : Forces 13 101 13 [1,3,10,12,7,9,8,0,2,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step269099 : Forces 13 101 13 [1,3,10,0,7,9,8,12,2,0,6,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269100 : Forces 13 101 13 [1,3,10,0,7,9,8,0,2,12,6,5] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step181248 : Forces 13 101 12 [1,3,10,0,7,9,8,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step269097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269099⟩, True.intro⟩, step269100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113521 : Forces 13 101 11 [1,3,10,0,7,9,8,0,2,0,6,5] [] Required := by
  refine advance 10 12 ?_ step181248
  decide +kernel

theorem step113522 : Forces 13 101 11 [1,3,0,10,7,9,8,0,2,0,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step113523 : Forces 13 101 11 [1,3,0,0,7,9,8,10,2,0,6,5] [] Required := by
  refine priced 9997 [(357,p 0x326292314814a39134618830c2),(714,p 0x19314918a40d2c418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step113524 : Forces 13 101 11 [1,3,0,0,7,9,8,0,2,10,6,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step60902 : Forces 13 101 10 [1,3,0,0,7,9,8,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step113520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113521⟩, step113522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113523⟩, True.intro⟩, step113524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60903 : Forces 13 101 10 [1,3,0,0,7,0,8,9,2,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step60904 : Forces 13 101 10 [1,3,0,0,7,0,8,0,2,9,6,5] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28447 : Forces 13 101 9 [1,3,0,0,7,0,8,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step60899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60900⟩, step60901⟩, True.intro⟩, step60902⟩, True.intro⟩, step60903⟩, True.intro⟩, step60904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28448 : Forces 13 101 9 [1,3,0,0,7,0,0,8,2,0,6,5] [] Required := by
  refine priced 10003 [(256,p 0x32629231482a992628f34518828c2),(257,p 0x32629231482a992628d34518828c2),(256,p 0x32629231482a992628d2c518828c2),(257,p 0x326292314826990628d2c518828c2),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step28449 : Forces 13 101 9 [1,3,0,0,7,0,0,0,2,8,6,5] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13034 : Forces 13 101 8 [1,3,0,0,7,0,0,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step28443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28444⟩, step28445⟩, True.intro⟩, step28446⟩, step28447⟩, step28448⟩, True.intro⟩, step28449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28450 : Forces 13 101 9 [1,3,0,0,0,7,0,0,2,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28451 : Forces 13 101 9 [1,3,8,0,0,7,0,0,2,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step28452 : Forces 13 101 9 [1,3,0,8,0,7,0,0,2,0,6,5] [] Required := by
  refine priced 51 [(1,p 0x32629265728e626394834618830c2),(2,p 0x3262925d324e61e39482c518828c2),(1,p 0x32629255324e61e39482c418820c2),(2,p 0x32629255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step60905 : Forces 13 101 10 [1,3,0,0,8,7,0,0,2,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step60906 : Forces 13 101 10 [1,3,9,0,8,7,0,0,2,0,6,5] [] Required := by
  refine priced 11 [(1,p 0x1931492a992730739468a41852082902),(2,p 0xa94a4933c73982108)] ?_
  decide +kernel

theorem step60907 : Forces 13 101 10 [1,3,0,9,8,7,0,0,2,0,6,5] [] Required := by
  refine priced 10003 [(526,p 0x19314932a92730839439c834518828c2),(527,p 0x1931492e992730739439c82c518828c2),(526,p 0xa52839ce)] ?_
  decide +kernel

theorem step113525 : Forces 13 101 11 [1,3,0,0,8,7,9,0,2,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269101 : Forces 13 101 13 [1,3,10,0,8,7,9,0,2,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269102 : Forces 13 101 13 [1,3,10,12,8,7,9,0,2,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step269103 : Forces 13 101 13 [1,3,10,0,8,7,9,12,2,0,6,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269104 : Forces 13 101 13 [1,3,10,0,8,7,9,0,2,12,6,5] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step181249 : Forces 13 101 12 [1,3,10,0,8,7,9,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step269101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269103⟩, True.intro⟩, step269104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113526 : Forces 13 101 11 [1,3,10,0,8,7,9,0,2,0,6,5] [] Required := by
  refine advance 10 12 ?_ step181249
  decide +kernel

theorem step113527 : Forces 13 101 11 [1,3,0,10,8,7,9,0,2,0,6,5] [] Required := by
  refine priced 10001 [(435,p 0x64c524c9483894184a0a34618828c2),(217,p 0x32629254941c4a0c2c518820c2),(218,p 0x32629254941c4a0c24418820c2),(434,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step113528 : Forces 13 101 11 [1,3,0,0,8,7,9,10,2,0,6,5] [] Required := by
  refine priced 9997 [(357,p 0x326292314814a39134618830c2),(714,p 0x19314918a40d2c418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step113529 : Forces 13 101 11 [1,3,0,0,8,7,9,0,2,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step60908 : Forces 13 101 10 [1,3,0,0,8,7,9,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step113525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113526⟩, step113527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113528⟩, True.intro⟩, step113529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60909 : Forces 13 101 10 [1,3,0,0,8,7,0,9,2,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step60910 : Forces 13 101 10 [1,3,0,0,8,7,0,0,2,9,6,5] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28453 : Forces 13 101 9 [1,3,0,0,8,7,0,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step60905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60906⟩, step60907⟩, True.intro⟩, True.intro⟩, step60908⟩, step60909⟩, True.intro⟩, step60910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60911 : Forces 13 101 10 [1,3,0,0,0,7,8,0,2,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step60912 : Forces 13 101 10 [1,3,9,0,0,7,8,0,2,0,6,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step60913 : Forces 13 101 10 [1,3,0,9,0,7,8,0,2,0,6,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step113530 : Forces 13 101 11 [1,3,0,0,9,7,8,0,2,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269105 : Forces 13 101 13 [1,3,10,0,9,7,8,0,2,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269106 : Forces 13 101 13 [1,3,10,12,9,7,8,0,2,0,6,5] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step269107 : Forces 13 101 13 [1,3,10,0,9,7,8,12,2,0,6,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269108 : Forces 13 101 13 [1,3,10,0,9,7,8,0,2,12,6,5] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step181250 : Forces 13 101 12 [1,3,10,0,9,7,8,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step269105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269107⟩, True.intro⟩, step269108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113531 : Forces 13 101 11 [1,3,10,0,9,7,8,0,2,0,6,5] [] Required := by
  refine advance 10 12 ?_ step181250
  decide +kernel

theorem step113532 : Forces 13 101 11 [1,3,0,10,9,7,8,0,2,0,6,5] [] Required := by
  refine priced 10001 [(435,p 0x64c524c9483894184a0a34618828c2),(217,p 0x32629254941c4a0c2c518820c2),(218,p 0x32629254941c4a0c24418820c2),(434,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step113533 : Forces 13 101 11 [1,3,0,0,9,7,8,10,2,0,6,5] [] Required := by
  refine priced 9997 [(357,p 0x326292314814a39134618830c2),(714,p 0x19314918a40d2c418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step113534 : Forces 13 101 11 [1,3,0,0,9,7,8,0,2,10,6,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step60914 : Forces 13 101 10 [1,3,0,0,9,7,8,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step113530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113531⟩, step113532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113533⟩, True.intro⟩, step113534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60915 : Forces 13 101 10 [1,3,0,0,0,7,8,9,2,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step60916 : Forces 13 101 10 [1,3,0,0,0,7,8,0,2,9,6,5] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28454 : Forces 13 101 9 [1,3,0,0,0,7,8,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step60911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60912⟩, step60913⟩, step60914⟩, True.intro⟩, True.intro⟩, step60915⟩, True.intro⟩, step60916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28455 : Forces 13 101 9 [1,3,0,0,0,7,0,8,2,0,6,5] [] Required := by
  refine priced 68 [(3,p 0x32629231482a49cc44f2c518828c2),(1,p 0x32629231482a49cc44d2c518828c2),(3,p 0x32629231482649cc44d2c518828c2),(1,p 0x294a2641cc3491c318818c2)] ?_
  decide +kernel

theorem step28456 : Forces 13 101 9 [1,3,0,0,0,7,0,0,2,8,6,5] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13035 : Forces 13 101 8 [1,3,0,0,0,7,0,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step28450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28451⟩, step28452⟩, step28453⟩, True.intro⟩, step28454⟩, step28455⟩, True.intro⟩, step28456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28457 : Forces 13 101 9 [1,3,0,0,0,0,7,0,2,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step28458 : Forces 13 101 9 [1,3,8,0,0,0,7,0,2,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step28459 : Forces 13 101 9 [1,3,0,8,0,0,7,0,2,0,6,5] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step60917 : Forces 13 101 10 [1,3,0,0,8,0,7,0,2,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step113535 : Forces 13 101 11 [1,3,9,0,8,0,7,0,2,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step113536 : Forces 13 101 11 [1,3,9,10,8,0,7,0,2,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step408706 : Forces 13 101 15 [1,3,9,0,8,10,7,0,2,0,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408707 : Forces 13 101 15 [1,3,9,14,8,10,7,0,2,0,6,5] [] Required := by
  refine priced 10002 [(204,p 0x64c524c9283894184a0a),(204,p 0x64c524b9283894184a0a),(204,p 0x3262925c941c4a0c),(102,p 0x3262924c941c4a0c),(204,p 0x3262924c941c420c),(511,p 0x193149264a0e),(204,p 0x4a10)] ?_
  decide +kernel

theorem step434115 : Forces 13 101 16 [1,3,9,0,8,10,7,14,2,0,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434116 : Forces 13 101 16 [1,3,9,15,8,10,7,14,2,0,6,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step434117 : Forces 13 101 16 [1,3,9,0,8,10,7,14,2,15,6,5] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step408708 : Forces 13 101 15 [1,3,9,0,8,10,7,14,2,0,6,5] [] Required := by
  refine splitGap ?_ step434115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408709 : Forces 13 101 15 [1,3,9,0,8,10,7,0,2,14,6,5] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step358511 : Forces 13 101 14 [1,3,9,0,8,10,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step408706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408708⟩, True.intro⟩, step408709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269109 : Forces 13 101 13 [1,3,9,0,8,10,7,0,2,0,6,5] [] Required := by
  refine advance 0 3 ?_ step358511
  decide +kernel

theorem step181251 : Forces 13 101 12 [1,3,9,0,8,10,7,0,2,0,6,5] [] Required := by
  refine advance 1 3 ?_ step269109
  decide +kernel

theorem step113537 : Forces 13 101 11 [1,3,9,0,8,10,7,0,2,0,6,5] [] Required := by
  refine advance 10 12 ?_ step181251
  decide +kernel

theorem step113538 : Forces 13 101 11 [1,3,9,0,8,0,7,10,2,0,6,5] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step113539 : Forces 13 101 11 [1,3,9,0,8,0,7,0,2,10,6,5] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step60918 : Forces 13 101 10 [1,3,9,0,8,0,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step113535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113536⟩, True.intro⟩, step113537⟩, True.intro⟩, step113538⟩, True.intro⟩, step113539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60919 : Forces 13 101 10 [1,3,0,9,8,0,7,0,2,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x1931492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step113540 : Forces 13 101 11 [1,3,0,0,8,9,7,0,2,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269110 : Forces 13 101 13 [1,3,10,0,8,9,7,0,2,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269111 : Forces 13 101 13 [1,3,10,12,8,9,7,0,2,0,6,5] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step269112 : Forces 13 101 13 [1,3,10,0,8,9,7,12,2,0,6,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269113 : Forces 13 101 13 [1,3,10,0,8,9,7,0,2,12,6,5] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step181252 : Forces 13 101 12 [1,3,10,0,8,9,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step269110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269112⟩, True.intro⟩, step269113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113541 : Forces 13 101 11 [1,3,10,0,8,9,7,0,2,0,6,5] [] Required := by
  refine advance 10 12 ?_ step181252
  decide +kernel

theorem step113542 : Forces 13 101 11 [1,3,0,10,8,9,7,0,2,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x64c524b948389418420a2c518828c2),(417,p 0x193149264a0e24418820c2)] ?_
  decide +kernel

theorem step113543 : Forces 13 101 11 [1,3,0,0,8,9,7,10,2,0,6,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step113544 : Forces 13 101 11 [1,3,0,0,8,9,7,0,2,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step60920 : Forces 13 101 10 [1,3,0,0,8,9,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step113540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113541⟩, step113542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113543⟩, True.intro⟩, step113544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60921 : Forces 13 101 10 [1,3,0,0,8,0,7,9,2,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step60922 : Forces 13 101 10 [1,3,0,0,8,0,7,0,2,9,6,5] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28460 : Forces 13 101 9 [1,3,0,0,8,0,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step60917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60918⟩, step60919⟩, True.intro⟩, step60920⟩, True.intro⟩, step60921⟩, True.intro⟩, step60922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60923 : Forces 13 101 10 [1,3,0,0,0,8,7,0,2,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step60924 : Forces 13 101 10 [1,3,9,0,0,8,7,0,2,0,6,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step60925 : Forces 13 101 10 [1,3,0,9,0,8,7,0,2,0,6,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step113545 : Forces 13 101 11 [1,3,0,0,9,8,7,0,2,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269114 : Forces 13 101 13 [1,3,10,0,9,8,7,0,2,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269115 : Forces 13 101 13 [1,3,10,12,9,8,7,0,2,0,6,5] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step269116 : Forces 13 101 13 [1,3,10,0,9,8,7,12,2,0,6,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269117 : Forces 13 101 13 [1,3,10,0,9,8,7,0,2,12,6,5] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step181253 : Forces 13 101 12 [1,3,10,0,9,8,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step269114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269116⟩, True.intro⟩, step269117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113546 : Forces 13 101 11 [1,3,10,0,9,8,7,0,2,0,6,5] [] Required := by
  refine advance 10 12 ?_ step181253
  decide +kernel

theorem step113547 : Forces 13 101 11 [1,3,0,10,9,8,7,0,2,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x64c524b948389418420a2c518828c2),(417,p 0x193149264a0e24418820c2)] ?_
  decide +kernel

theorem step113548 : Forces 13 101 11 [1,3,0,0,9,8,7,10,2,0,6,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step113549 : Forces 13 101 11 [1,3,0,0,9,8,7,0,2,10,6,5] [] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step60926 : Forces 13 101 10 [1,3,0,0,9,8,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step113545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113546⟩, step113547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113548⟩, True.intro⟩, step113549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60927 : Forces 13 101 10 [1,3,0,0,0,8,7,9,2,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step60928 : Forces 13 101 10 [1,3,0,0,0,8,7,0,2,9,6,5] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28461 : Forces 13 101 9 [1,3,0,0,0,8,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step60923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60924⟩, step60925⟩, step60926⟩, True.intro⟩, True.intro⟩, step60927⟩, True.intro⟩, step60928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28462 : Forces 13 101 9 [1,3,0,0,0,0,7,8,2,0,6,5] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41344d2c518828c2),(555,p 0x19314918a41344d2c418820c2),(1111,p 0x1a59218c6)] ?_
  decide +kernel

theorem step28463 : Forces 13 101 9 [1,3,0,0,0,0,7,0,2,8,6,5] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13036 : Forces 13 101 8 [1,3,0,0,0,0,7,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step28457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28458⟩, step28459⟩, step28460⟩, step28461⟩, True.intro⟩, step28462⟩, True.intro⟩, step28463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13037 : Forces 13 101 8 [1,3,0,0,0,0,0,7,2,0,6,5] [] Required := by
  refine priced 10000 [(170,p 0x64c52462906554d134618830c2),(228,p 0x64c524629055344f2c518828c2),(341,p 0x64c524629055344d2c518828c2),(227,p 0x64c52462904d344d2c518828c2),(57,p 0x52944d12c924418820c2)] ?_
  decide +kernel

theorem step13038 : Forces 13 101 8 [1,3,0,0,0,0,0,0,2,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step6016 : Forces 13 101 7 [1,3,0,0,0,0,0,0,2,0,6,5] [] Required := by
  refine splitGap ?_ step13031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13032⟩, step13033⟩, step13034⟩, step13035⟩, step13036⟩, step13037⟩, True.intro⟩, step13038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step726 : Forces 13 101 5 [1,0,3,0,0,0,0,0,2,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2c98a4994d344f1483162882),(1,p 0xcb2c98a4934d13cd1083122082),(1,p 0xcb262944d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step727 : Forces 13 101 5 [1,4,3,0,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x65964c524baa9a278c41862083102),(385,p 0x65964c524aa689e68a41852082902),(384,p 0x65964b5249a689e58841842082102),(289,p 0x65964a5249a289e58841842082102),(384,p 0x65964a5249a279a58841842082102),(1026,p 0x659294a2679a294a),(353,p 0x657294a2279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step728 : Forces 13 101 5 [1,0,3,4,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10001 [(166,p 0x65964c524cae9a639481ca31a2882),(470,p 0x65964c524ca699e314818a3162882),(9,p 0x65964c524ba699e314814a3122082),(46,p 0x65964c5249a699e314814a3122082),(9,p 0x65964c5249a699e294814a3122082),(461,p 0x65964c5249a699e294814a3121882),(10,p 0x65964c5249a689e294814a3121882),(46,p 0x32cb262924d344f14a4121882),(9,p 0x32cb262924d33cf14a4121882),(64,p 0xcb2c98a4933cf18a50e1882),(369,p 0x3262d63cd14a50e1882),(74,p 0x325ad6)] ?_
  decide +kernel

theorem step729 : Forces 13 101 5 [1,0,3,0,4,0,0,0,2,0,0,0] [] Required := by
  refine priced 10000 [(192,p 0x65964c524caea92628f1c831a3082),(385,p 0x65964c524baa992628d1883162882),(577,p 0x65964c524aa678e628b1483122082),(192,p 0x32c94a5113cf18c50e1882),(192,p 0x3262d63cd18c50e1882),(1347,p 0x325ad6)] ?_
  decide +kernel

theorem step730 : Forces 13 101 5 [1,0,3,0,0,4,0,0,2,0,0,0] [] Required := by
  refine priced 10002 [(143,p 0x65964c524cae51cc4cf1c831a3082),(290,p 0x65964c524ca649cc4cd18831a3082),(320,p 0x65964c524aa649cc3cd1083122082),(28,p 0x65964c5249a641cc3cd1083122082),(319,p 0x65964c5249a641cc3cb1083122082),(234,p 0x65964b52499e39cc3c910830e1882),(183,p 0x1964a52899e39cc34910830e1882)] ?_
  decide +kernel

theorem step731 : Forces 13 101 5 [1,0,3,0,0,0,4,0,2,0,0,0] [] Required := by
  refine priced 10002 [(261,p 0x65964c524c9683934cf1c83162882),(49,p 0x65964c524c9683934cf1883162882),(131,p 0x65964c524c9683934cd1483162882),(49,p 0x65964c524b94839344d1483162882),(147,p 0x65964c52499283913cd1483122082),(490,p 0x65964c52499283913cd1083122082),(148,p 0x65964c524992838f3cb1083122082),(343,p 0xc98b58d14a50e1882)] ?_
  decide +kernel

theorem step732 : Forces 13 101 5 [1,0,3,0,0,0,0,4,2,0,0,0] [] Required := by
  refine priced 10001 [(166,p 0x65964c52462905d34cf1c831a2882),(470,p 0x65964c52462904d33cd1883162882),(9,p 0x65964c5245a904d33cd1483122082),(46,p 0x32cb262924d33cd1483122082),(9,p 0x32cb262924d33cb1483122082),(461,p 0x32cb262924d33cb1483121882),(10,p 0x32cb262924d13cb1483121882),(46,p 0x32cb262924d13cb1083121882),(9,p 0x32cb262924cf3cb1083121882),(64,p 0x32cb262923cf34910830e1882),(369,p 0x3262d63cd14a50e1882),(74,p 0x325ad6)] ?_
  decide +kernel

theorem step733 : Forces 13 101 5 [1,0,3,0,0,0,0,0,2,4,0,0] [] Required := by
  refine priced 10001 [(166,p 0x659316a18b4995d34cf1c831a2882),(470,p 0x659316a18b4994d33cd1883162882),(9,p 0x659316a18b4974d33cd1483122082),(46,p 0x659316a18b4934d33cd1483122082),(9,p 0x659316a18b4934d33cb1483122082),(461,p 0x659316a18b4934d33cb1483121882),(10,p 0x659316a18b4934d13cb1483121882),(46,p 0x659316a18b4934d13cb1083121882),(9,p 0x659316a18b4934cf3cb1083121882),(64,p 0x659316a18b4933cf34910830e1882),(369,p 0x3262d63cd14a50e1882),(74,p 0x325ad6)] ?_
  decide +kernel

theorem step734 : Forces 13 101 5 [1,0,3,0,0,0,0,0,2,0,4,0] [] Required := by
  refine priced 10000 [(161,p 0x64c62cc98a4995d54cf1c831a3082),(323,p 0x64c62cc98a4994d344d1883162882),(161,p 0x64c62cc98a4974d33cd1883122082),(484,p 0x64c62cc98a4934d13cb1483122082),(161,p 0x64c62cc98a4934cf3c910830e1882),(162,p 0xc98c5913cd14a50e1882),(161,p 0x3263163cd14a50e1882)] ?_
  decide +kernel

theorem step2301 : Forces 13 101 6 [1,0,3,0,0,0,0,0,2,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f1483162882),(1,p 0x32c98a4934d13cd1083122082),(1,p 0x3262944d13cd14840e1882)] ?_
  decide +kernel

theorem step2302 : Forces 13 101 6 [1,5,3,0,0,0,0,0,2,0,0,4] [] Required := by
  refine priced 10002 [(147,p 0x1964c524caa9a668c41862083102),(65,p 0x1964c524baa9a668c41852082902),(32,p 0x1964c524aa689e68c41852082902),(619,p 0x1964c524aa689e68a41842082102),(456,p 0x1964c524aa679e58a41842082102),(33,p 0x1964c5249a679e58a41842082102),(163,p 0x316b2679e314a),(439,p 0x316b2679e294a),(163,p 0xc5ac79e294a)] ?_
  decide +kernel

theorem step2303 : Forces 13 101 6 [1,0,3,5,0,0,0,0,2,0,0,4] [] Required := by
  refine priced 10004 [(198,p 0x1964c524cb2ba2414820a31a3082),(39,p 0x1964c524cae99e39481ca3162882),(237,p 0x1964c524baa89e314818a3162882),(40,p 0x1964c524ba689e314818a3122082),(277,p 0x1964c5249a689e314814a3122082),(39,p 0x1964c5249a689a314814a3122082),(296,p 0x1964a5249a289a294814a3122082),(317,p 0xcb252924d144d14a4122082)] ?_
  decide +kernel

theorem step2304 : Forces 13 101 6 [1,0,3,0,5,0,0,0,2,0,0,4] [] Required := by
  refine priced 10004 [(152,p 0x1964c524cae992628f1c831a3082),(454,p 0x1964c524baa990628d1883162882),(152,p 0x1964c524ba6990628d1883162882),(454,p 0x1964c5249a678e628b14830e1882),(303,p 0xc94a5113cd18c50e1882),(152,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step2305 : Forces 13 101 6 [1,0,3,0,0,5,0,0,2,0,0,4] [] Required := by
  refine priced 10000 [(313,p 0x1964c524ba649cc44d1883122082),(937,p 0x1964c524aa649cc3cd1883122082),(312,p 0x195ca52499e39cc18a50e1882),(313,p 0xc5ac39ce14a50e1882)] ?_
  decide +kernel

theorem step2306 : Forces 13 101 6 [1,0,3,0,0,0,5,0,2,0,0,4] [] Required := by
  refine priced 6 [(1,p 0x1964c52499283933cb1483122082)] ?_
  decide +kernel

theorem step2307 : Forces 13 101 6 [1,0,3,0,0,0,0,5,2,0,0,4] [] Required := by
  refine priced 10003 [(867,p 0x1964c52462905534cd1883162882),(133,p 0x1964c52462904d334b1083122082),(67,p 0x3252944d32c910830e1882),(66,p 0x64a52878c630910830e1882),(67,p 0xc5ac78c630910830e1882),(267,p 0xc5ac318c10840e1882)] ?_
  decide +kernel

theorem step2308 : Forces 13 101 6 [1,0,3,0,0,0,0,0,2,5,0,4] [] Required := by
  refine priced 10009 [(313,p 0x19316a18b49965554f1c831e3882),(625,p 0x19316a18b49544f3cb1483122082),(625,p 0x19316a16b49544f34910830e1882)] ?_
  decide +kernel

theorem step6017 : Forces 13 101 7 [1,0,3,0,0,0,0,0,2,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step6018 : Forces 13 101 7 [1,6,3,0,0,0,0,0,2,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step6019 : Forces 13 101 7 [1,0,3,6,0,0,0,0,2,0,5,4] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step6020 : Forces 13 101 7 [1,0,3,0,6,0,0,0,2,0,5,4] [] Required := by
  refine priced 10000 [(139,p 0x64c524caa992628f1883162882),(69,p 0x64c524caa992628d1883162882),(139,p 0x64c524ca6992628d1883162882),(417,p 0x64c524ba6990628d1883162882),(555,p 0x64c5249a678e628b14830e1882),(417,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step6021 : Forces 13 101 7 [1,0,3,0,0,6,0,0,2,0,5,4] [] Required := by
  refine priced 10002 [(221,p 0x64c524caa49cc4cf1c831a3082),(73,p 0x64c524aa649cc3cd1883162882),(809,p 0x64c524aa649cc3cd1483122082),(515,p 0x1729492678e730d10840e1882),(73,p 0xa52899e39cc18a50e1882)] ?_
  decide +kernel

theorem step6022 : Forces 13 101 7 [1,0,3,0,0,0,6,0,2,0,5,4] [] Required := by
  refine priced 10000 [(303,p 0x64c524c9683934cf1c83162882),(379,p 0x64c52499283933cb1483122082),(606,p 0x64c52499283913cb1483122082),(151,p 0x64b52499283913cb10830e1882),(303,p 0xd14a50a1082),(228,p 0x14a50a1082)] ?_
  decide +kernel

theorem step6023 : Forces 13 101 7 [1,0,3,0,0,0,0,6,2,0,5,4] [] Required := by
  refine priced 9999 [(648,p 0x64c52462904d34cd1883162882),(185,p 0x64c52462904d344d1483122082),(278,p 0x64c52462904d334b1483122082),(46,p 0x44d2c910830e1882),(417,p 0x1134b10840e1882),(46,p 0x22318c10840e1882)] ?_
  decide +kernel

theorem step6024 : Forces 13 101 7 [1,0,3,0,0,0,0,0,2,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step2309 : Forces 13 101 6 [1,0,3,0,0,0,0,0,2,0,5,4] [] Required := by
  refine splitGap ?_ step6017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6018⟩, True.intro⟩, step6019⟩, step6020⟩, step6021⟩, step6022⟩, step6023⟩, True.intro⟩, step6024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step735 : Forces 13 101 5 [1,0,3,0,0,0,0,0,2,0,0,4] [] Required := by
  refine splitGap ?_ step2301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2302⟩, True.intro⟩, step2303⟩, step2304⟩, step2305⟩, step2306⟩, step2307⟩, True.intro⟩, step2308⟩, step2309⟩, True.intro⟩
  decide +kernel

theorem step149 : Forces 13 101 4 [1,0,3,0,0,0,0,0,2,0,0,0] [] Required := by
  refine splitGap ?_ step726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step727⟩, True.intro⟩, step728⟩, step729⟩, step730⟩, step731⟩, step732⟩, True.intro⟩, step733⟩, step734⟩, step735⟩
  decide +kernel

theorem step150 : Forces 13 101 4 [1,0,0,3,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10003 [(233,p 0xcb2c98a4995d33c72906962882),(232,p 0xcb2c98a4974d33c72906962882),(233,p 0xcb2c98a4974d33c72905962882),(465,p 0xcb2c98a4974d33c72905922082),(232,p 0xc98b58f18c60a1082)] ?_
  decide +kernel

end Pure13L101
