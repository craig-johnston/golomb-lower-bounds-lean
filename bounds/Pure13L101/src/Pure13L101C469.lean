import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28585 : Forces 13 101 9 [1,4,0,0,6,0,7,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61054 : Forces 13 101 10 [1,4,8,0,6,0,7,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61055 : Forces 13 101 10 [1,4,8,9,6,0,7,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step113753 : Forces 13 101 11 [1,4,8,0,6,9,7,0,2,0,0,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step113754 : Forces 13 101 11 [1,4,8,10,6,9,7,0,2,0,0,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step113755 : Forces 13 101 11 [1,4,8,0,6,9,7,10,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step113756 : Forces 13 101 11 [1,4,8,0,6,9,7,0,2,10,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step113757 : Forces 13 101 11 [1,4,8,0,6,9,7,0,2,0,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step61056 : Forces 13 101 10 [1,4,8,0,6,9,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step113753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113755⟩, True.intro⟩, step113756⟩, step113757⟩, True.intro⟩
  decide +kernel

theorem step61057 : Forces 13 101 10 [1,4,8,0,6,0,7,9,2,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step61058 : Forces 13 101 10 [1,4,8,0,6,0,7,0,2,9,0,3] [] Required := by
  refine priced 10002 [(952,p 0x3262d431692a520e4c731468a41852082902),(477,p 0xc98b50c5a4a92838f1cc5162106),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step61059 : Forces 13 101 10 [1,4,8,0,6,0,7,0,2,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28586 : Forces 13 101 9 [1,4,8,0,6,0,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61055⟩, True.intro⟩, step61056⟩, True.intro⟩, step61057⟩, True.intro⟩, step61058⟩, step61059⟩, True.intro⟩
  decide +kernel

theorem step28587 : Forces 13 101 9 [1,4,0,8,6,0,7,0,2,0,0,3] [] Required := by
  refine priced 10001 [(106,p 0x659314932620e54931441883c618830c2),(320,p 0x659314932520e4c831439882c518828c2),(319,p 0x65931492a520e4c731439882c518828c2),(319,p 0x65931492a4a0e4c731439882c518828c2),(319,p 0x1954a524318c)] ?_
  decide +kernel

theorem step61060 : Forces 13 101 10 [1,4,0,0,6,8,7,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61061 : Forces 13 101 10 [1,4,9,0,6,8,7,0,2,0,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step61062 : Forces 13 101 10 [1,4,0,9,6,8,7,0,2,0,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step61063 : Forces 13 101 10 [1,4,0,0,6,8,7,9,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step61064 : Forces 13 101 10 [1,4,0,0,6,8,7,0,2,9,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d4316932520e290612828f34618830c2),(294,p 0xc98b50c5a4992838d24318818c2),(589,p 0x3262d4316912840b1c318818c2)] ?_
  decide +kernel

theorem step113758 : Forces 13 101 11 [1,4,0,0,6,8,7,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113759 : Forces 13 101 11 [1,4,10,0,6,8,7,0,2,0,9,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113760 : Forces 13 101 11 [1,4,0,10,6,8,7,0,2,0,9,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113761 : Forces 13 101 11 [1,4,0,0,6,8,7,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113762 : Forces 13 101 11 [1,4,0,0,6,8,7,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61065 : Forces 13 101 10 [1,4,0,0,6,8,7,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step113758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113759⟩, step113760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113761⟩, True.intro⟩, step113762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28588 : Forces 13 101 9 [1,4,0,0,6,8,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61061⟩, step61062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61063⟩, True.intro⟩, step61064⟩, step61065⟩, True.intro⟩
  decide +kernel

theorem step28589 : Forces 13 101 9 [1,4,0,0,6,0,7,8,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step28590 : Forces 13 101 9 [1,4,0,0,6,0,7,0,2,8,0,3] [] Required := by
  refine priced 10001 [(500,p 0x64c5a862d264a41c992628f34518828c2),(500,p 0x64c5a862d254941c78e628d2c418820c2),(167,p 0x64c5a862d254941c78e628b1c318818c2),(333,p 0x19316a18b48942078e628b1c318818c2)] ?_
  decide +kernel

theorem step61066 : Forces 13 101 10 [1,4,0,0,6,0,7,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step113763 : Forces 13 101 11 [1,4,9,0,6,0,7,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step113764 : Forces 13 101 11 [1,4,9,10,6,0,7,0,2,0,8,3] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4c73143188),(370,p 0xc98a49325071e318a),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step269441 : Forces 13 101 13 [1,4,9,0,6,10,7,0,2,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269442 : Forces 13 101 13 [1,4,9,12,6,10,7,0,2,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step269443 : Forces 13 101 13 [1,4,9,0,6,10,7,12,2,0,8,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269444 : Forces 13 101 13 [1,4,9,0,6,10,7,0,2,12,8,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step181588 : Forces 13 101 12 [1,4,9,0,6,10,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step269441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269443⟩, True.intro⟩, step269444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113765 : Forces 13 101 11 [1,4,9,0,6,10,7,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step181588
  decide +kernel

theorem step113766 : Forces 13 101 11 [1,4,9,0,6,0,7,10,2,0,8,3] [] Required := by
  refine priced 9996 [(345,p 0xc98a48c5205a8e4c931468c41852082902),(345,p 0x64c52462904c931468c41852082902),(344,p 0x64c52462904c931468a41852082902)] ?_
  decide +kernel

theorem step113767 : Forces 13 101 11 [1,4,9,0,6,0,7,0,2,10,8,3] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step61067 : Forces 13 101 10 [1,4,9,0,6,0,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113764⟩, True.intro⟩, step113765⟩, True.intro⟩, step113766⟩, True.intro⟩, step113767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113768 : Forces 13 101 11 [1,4,0,9,6,0,7,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113769 : Forces 13 101 11 [1,4,10,9,6,0,7,0,2,0,8,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step269445 : Forces 13 101 13 [1,4,0,9,6,10,7,0,2,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269446 : Forces 13 101 13 [1,4,12,9,6,10,7,0,2,0,8,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269447 : Forces 13 101 13 [1,4,0,9,6,10,7,12,2,0,8,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269448 : Forces 13 101 13 [1,4,0,9,6,10,7,0,2,12,8,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step181589 : Forces 13 101 12 [1,4,0,9,6,10,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step269445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269447⟩, True.intro⟩, step269448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113770 : Forces 13 101 11 [1,4,0,9,6,10,7,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step181589
  decide +kernel

theorem step113771 : Forces 13 101 11 [1,4,0,9,6,0,7,10,2,0,8,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314418834518828c2),(2,p 0x64c52462904c831431882c518828c2)] ?_
  decide +kernel

theorem step113772 : Forces 13 101 11 [1,4,0,9,6,0,7,0,2,10,8,3] [] Required := by
  refine priced 9 [(1,p 0x2e520e4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step61068 : Forces 13 101 10 [1,4,0,9,6,0,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113769⟩, True.intro⟩, True.intro⟩, step113770⟩, True.intro⟩, step113771⟩, True.intro⟩, step113772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113773 : Forces 13 101 11 [1,4,0,0,6,9,7,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113774 : Forces 13 101 11 [1,4,10,0,6,9,7,0,2,0,8,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step113775 : Forces 13 101 11 [1,4,0,10,6,9,7,0,2,0,8,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step113776 : Forces 13 101 11 [1,4,0,0,6,9,7,10,2,0,8,3] [] Required := by
  refine priced 41 [(1,p 0x64c5246290314714a30f2c518828c2),(3,p 0x19314918a40f2c518828c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step113777 : Forces 13 101 11 [1,4,0,0,6,9,7,0,2,10,8,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step61069 : Forces 13 101 10 [1,4,0,0,6,9,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113774⟩, step113775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113776⟩, True.intro⟩, step113777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61070 : Forces 13 101 10 [1,4,0,0,6,0,7,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61071 : Forces 13 101 10 [1,4,0,0,6,0,7,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28591 : Forces 13 101 9 [1,4,0,0,6,0,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61067⟩, step61068⟩, True.intro⟩, step61069⟩, True.intro⟩, step61070⟩, True.intro⟩, step61071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13085 : Forces 13 101 8 [1,4,0,0,6,0,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28586⟩, step28587⟩, True.intro⟩, step28588⟩, True.intro⟩, step28589⟩, True.intro⟩, step28590⟩, step28591⟩, True.intro⟩
  decide +kernel

theorem step13086 : Forces 13 101 8 [1,4,0,0,6,0,0,7,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step13087 : Forces 13 101 8 [1,4,0,0,6,0,0,0,2,7,0,3] [] Required := by
  refine priced 9998 [(103,p 0xc98b50c5a4caea92628f34618830c2),(103,p 0xc98b50c5a4caaa92628f34618830c2),(103,p 0xc98b50c5a4caaa92628f34518828c2),(516,p 0xc98b50c5a4aa678e628d2c418820c2),(412,p 0xc98b50c5a4aa678e628d24318818c2),(309,p 0xc98b50c5a4aa278e628b24318818c2)] ?_
  decide +kernel

theorem step28592 : Forces 13 101 9 [1,4,0,0,6,0,0,0,2,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step61072 : Forces 13 101 10 [1,4,8,0,6,0,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step61073 : Forces 13 101 10 [1,4,8,9,6,0,0,0,2,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step181590 : Forces 13 101 12 [1,4,8,0,6,9,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181591 : Forces 13 101 12 [1,4,8,11,6,9,0,0,2,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step408726 : Forces 13 101 15 [1,4,8,0,6,9,11,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408727 : Forces 13 101 15 [1,4,8,14,6,9,11,0,2,0,7,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step449401 : Forces 13 101 18 [1,4,8,0,6,9,11,14,2,0,7,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449402 : Forces 13 101 18 [1,4,8,17,6,9,11,14,2,0,7,3] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step449403 : Forces 13 101 18 [1,4,8,0,6,9,11,14,2,17,7,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step445177 : Forces 13 101 17 [1,4,8,0,6,9,11,14,2,0,7,3] [] Required := by
  refine splitGap ?_ step449401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434125 : Forces 13 101 16 [1,4,8,0,6,9,11,14,2,0,7,3] [] Required := by
  refine advance 7 9 ?_ step445177
  decide +kernel

theorem step408728 : Forces 13 101 15 [1,4,8,0,6,9,11,14,2,0,7,3] [] Required := by
  refine advance 4 6 ?_ step434125
  decide +kernel

theorem step408729 : Forces 13 101 15 [1,4,8,0,6,9,11,0,2,14,7,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step358588 : Forces 13 101 14 [1,4,8,0,6,9,11,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408728⟩, True.intro⟩, step408729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269449 : Forces 13 101 13 [1,4,8,0,6,9,11,0,2,0,7,3] [] Required := by
  refine advance 0 3 ?_ step358588
  decide +kernel

theorem step181592 : Forces 13 101 12 [1,4,8,0,6,9,11,0,2,0,7,3] [] Required := by
  refine advance 1 3 ?_ step269449
  decide +kernel

theorem step181593 : Forces 13 101 12 [1,4,8,0,6,9,0,11,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181594 : Forces 13 101 12 [1,4,8,0,6,9,0,0,2,11,7,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113778 : Forces 13 101 11 [1,4,8,0,6,9,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181591⟩, True.intro⟩, True.intro⟩, step181592⟩, step181593⟩, True.intro⟩, step181594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61074 : Forces 13 101 10 [1,4,8,0,6,9,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113778
  decide +kernel

theorem step181595 : Forces 13 101 12 [1,4,8,0,6,0,9,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181596 : Forces 13 101 12 [1,4,8,11,6,0,9,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step408730 : Forces 13 101 15 [1,4,8,0,6,11,9,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408731 : Forces 13 101 15 [1,4,8,14,6,11,9,0,2,0,7,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step434126 : Forces 13 101 16 [1,4,8,0,6,11,9,14,2,0,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434127 : Forces 13 101 16 [1,4,8,15,6,11,9,14,2,0,7,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step434128 : Forces 13 101 16 [1,4,8,0,6,11,9,14,2,15,7,3] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step408732 : Forces 13 101 15 [1,4,8,0,6,11,9,14,2,0,7,3] [] Required := by
  refine splitGap ?_ step434126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408733 : Forces 13 101 15 [1,4,8,0,6,11,9,0,2,14,7,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step358589 : Forces 13 101 14 [1,4,8,0,6,11,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408732⟩, True.intro⟩, step408733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269450 : Forces 13 101 13 [1,4,8,0,6,11,9,0,2,0,7,3] [] Required := by
  refine advance 0 3 ?_ step358589
  decide +kernel

theorem step181597 : Forces 13 101 12 [1,4,8,0,6,11,9,0,2,0,7,3] [] Required := by
  refine advance 1 3 ?_ step269450
  decide +kernel

theorem step181598 : Forces 13 101 12 [1,4,8,0,6,0,9,11,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181599 : Forces 13 101 12 [1,4,8,0,6,0,9,0,2,11,7,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113779 : Forces 13 101 11 [1,4,8,0,6,0,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181596⟩, True.intro⟩, step181597⟩, True.intro⟩, step181598⟩, True.intro⟩, step181599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61075 : Forces 13 101 10 [1,4,8,0,6,0,9,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113779
  decide +kernel

theorem step61076 : Forces 13 101 10 [1,4,8,0,6,0,0,9,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c831468a41852082902),(1,p 0x3c63182108),(1,p 0x318c)] ?_
  decide +kernel

theorem step61077 : Forces 13 101 10 [1,4,8,0,6,0,0,0,2,9,7,3] [] Required := by
  refine priced 4 [(1,p 0x4a5044d18c5162106),(1,p 0x1294113463142108)] ?_
  decide +kernel

theorem step28593 : Forces 13 101 9 [1,4,8,0,6,0,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61073⟩, True.intro⟩, step61074⟩, step61075⟩, step61076⟩, True.intro⟩, step61077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61078 : Forces 13 101 10 [1,4,0,8,6,0,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step61079 : Forces 13 101 10 [1,4,9,8,6,0,0,0,2,0,7,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step181600 : Forces 13 101 12 [1,4,0,8,6,9,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181601 : Forces 13 101 12 [1,4,11,8,6,9,0,0,2,0,7,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step269451 : Forces 13 101 13 [1,4,0,8,6,9,11,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269452 : Forces 13 101 13 [1,4,12,8,6,9,11,0,2,0,7,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269453 : Forces 13 101 13 [1,4,0,8,6,9,11,12,2,0,7,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step269454 : Forces 13 101 13 [1,4,0,8,6,9,11,0,2,12,7,3] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step181602 : Forces 13 101 12 [1,4,0,8,6,9,11,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269453⟩, True.intro⟩, step269454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181603 : Forces 13 101 12 [1,4,0,8,6,9,0,11,2,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step181604 : Forces 13 101 12 [1,4,0,8,6,9,0,0,2,11,7,3] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step113780 : Forces 13 101 11 [1,4,0,8,6,9,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181602⟩, step181603⟩, True.intro⟩, step181604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61080 : Forces 13 101 10 [1,4,0,8,6,9,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113780
  decide +kernel

theorem step181605 : Forces 13 101 12 [1,4,0,8,6,0,9,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181606 : Forces 13 101 12 [1,4,11,8,6,0,9,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269455 : Forces 13 101 13 [1,4,0,8,6,11,9,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269456 : Forces 13 101 13 [1,4,12,8,6,11,9,0,2,0,7,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269457 : Forces 13 101 13 [1,4,0,8,6,11,9,12,2,0,7,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step269458 : Forces 13 101 13 [1,4,0,8,6,11,9,0,2,12,7,3] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step181607 : Forces 13 101 12 [1,4,0,8,6,11,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269457⟩, True.intro⟩, step269458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181608 : Forces 13 101 12 [1,4,0,8,6,0,9,11,2,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c9314398834518828c2),(527,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step181609 : Forces 13 101 12 [1,4,0,8,6,0,9,0,2,11,7,3] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step113781 : Forces 13 101 11 [1,4,0,8,6,0,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181606⟩, True.intro⟩, True.intro⟩, step181607⟩, True.intro⟩, step181608⟩, True.intro⟩, step181609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61081 : Forces 13 101 10 [1,4,0,8,6,0,9,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113781
  decide +kernel

theorem step61082 : Forces 13 101 10 [1,4,0,8,6,0,0,9,2,0,7,3] [] Required := by
  refine priced 10000 [(333,p 0x19314918a4174c9314398834518828c2),(334,p 0x19314918a4154c9314318834518828c2),(333,p 0x19314918a4134c831431882c518828c2),(333,p 0x631818c6)] ?_
  decide +kernel

theorem step61083 : Forces 13 101 10 [1,4,0,8,6,0,0,0,2,9,7,3] [] Required := by
  refine priced 10003 [(455,p 0x6554c731439882c518828c2),(909,p 0x5533c7314318824418820c2),(454,p 0x4cf3c631418c6),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step28594 : Forces 13 101 9 [1,4,0,8,6,0,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61079⟩, True.intro⟩, True.intro⟩, step61080⟩, step61081⟩, step61082⟩, True.intro⟩, step61083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61084 : Forces 13 101 10 [1,4,0,0,6,8,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61085 : Forces 13 101 10 [1,4,9,0,6,8,0,0,2,0,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step181610 : Forces 13 101 12 [1,4,0,9,6,8,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181611 : Forces 13 101 12 [1,4,11,9,6,8,0,0,2,0,7,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step269459 : Forces 13 101 13 [1,4,0,9,6,8,11,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269460 : Forces 13 101 13 [1,4,12,9,6,8,11,0,2,0,7,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step269461 : Forces 13 101 13 [1,4,0,9,6,8,11,12,2,0,7,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269462 : Forces 13 101 13 [1,4,0,9,6,8,11,0,2,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step181612 : Forces 13 101 12 [1,4,0,9,6,8,11,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269461⟩, True.intro⟩, step269462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181613 : Forces 13 101 12 [1,4,0,9,6,8,0,11,2,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step181614 : Forces 13 101 12 [1,4,0,9,6,8,0,0,2,11,7,3] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step113782 : Forces 13 101 11 [1,4,0,9,6,8,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181612⟩, step181613⟩, True.intro⟩, step181614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61086 : Forces 13 101 10 [1,4,0,9,6,8,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113782
  decide +kernel

theorem step181615 : Forces 13 101 12 [1,4,0,0,6,8,9,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269463 : Forces 13 101 13 [1,4,11,0,6,8,9,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269464 : Forces 13 101 13 [1,4,11,12,6,8,9,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269465 : Forces 13 101 13 [1,4,11,0,6,8,9,12,2,0,7,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269466 : Forces 13 101 13 [1,4,11,0,6,8,9,0,2,12,7,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step181616 : Forces 13 101 12 [1,4,11,0,6,8,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269465⟩, True.intro⟩, step269466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181617 : Forces 13 101 12 [1,4,0,11,6,8,9,0,2,0,7,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step181618 : Forces 13 101 12 [1,4,0,0,6,8,9,11,2,0,7,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2)] ?_
  decide +kernel

theorem step181619 : Forces 13 101 12 [1,4,0,0,6,8,9,0,2,11,7,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step113783 : Forces 13 101 11 [1,4,0,0,6,8,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181616⟩, step181617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181618⟩, True.intro⟩, step181619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61087 : Forces 13 101 10 [1,4,0,0,6,8,9,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113783
  decide +kernel

theorem step61088 : Forces 13 101 10 [1,4,0,0,6,8,0,9,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step61089 : Forces 13 101 10 [1,4,0,0,6,8,0,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28595 : Forces 13 101 9 [1,4,0,0,6,8,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61085⟩, step61086⟩, True.intro⟩, True.intro⟩, step61087⟩, step61088⟩, True.intro⟩, step61089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61090 : Forces 13 101 10 [1,4,0,0,6,0,8,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181620 : Forces 13 101 12 [1,4,9,0,6,0,8,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181621 : Forces 13 101 12 [1,4,9,11,6,0,8,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269467 : Forces 13 101 13 [1,4,9,0,6,11,8,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269468 : Forces 13 101 13 [1,4,9,12,6,11,8,0,2,0,7,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step269469 : Forces 13 101 13 [1,4,9,0,6,11,8,12,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269470 : Forces 13 101 13 [1,4,9,0,6,11,8,0,2,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step181622 : Forces 13 101 12 [1,4,9,0,6,11,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269469⟩, True.intro⟩, step269470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181623 : Forces 13 101 12 [1,4,9,0,6,0,8,11,2,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181624 : Forces 13 101 12 [1,4,9,0,6,0,8,0,2,11,7,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step113784 : Forces 13 101 11 [1,4,9,0,6,0,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181621⟩, True.intro⟩, step181622⟩, True.intro⟩, step181623⟩, True.intro⟩, step181624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61091 : Forces 13 101 10 [1,4,9,0,6,0,8,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113784
  decide +kernel

theorem step181625 : Forces 13 101 12 [1,4,0,9,6,0,8,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181626 : Forces 13 101 12 [1,4,11,9,6,0,8,0,2,0,7,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step269471 : Forces 13 101 13 [1,4,0,9,6,11,8,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269472 : Forces 13 101 13 [1,4,12,9,6,11,8,0,2,0,7,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step269473 : Forces 13 101 13 [1,4,0,9,6,11,8,12,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269474 : Forces 13 101 13 [1,4,0,9,6,11,8,0,2,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step181627 : Forces 13 101 12 [1,4,0,9,6,11,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269473⟩, True.intro⟩, step269474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181628 : Forces 13 101 12 [1,4,0,9,6,0,8,11,2,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c9314398834518828c2),(527,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step269475 : Forces 13 101 13 [1,4,0,9,6,0,8,0,2,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step269476 : Forces 13 101 13 [1,4,12,9,6,0,8,0,2,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step269477 : Forces 13 101 13 [1,4,0,9,6,12,8,0,2,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step269478 : Forces 13 101 13 [1,4,0,9,6,0,8,12,2,11,7,3] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step181629 : Forces 13 101 12 [1,4,0,9,6,0,8,0,2,11,7,3] [] Required := by
  refine splitGap ?_ step269475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269476⟩, True.intro⟩, True.intro⟩, step269477⟩, True.intro⟩, step269478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113785 : Forces 13 101 11 [1,4,0,9,6,0,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181626⟩, True.intro⟩, True.intro⟩, step181627⟩, True.intro⟩, step181628⟩, True.intro⟩, step181629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61092 : Forces 13 101 10 [1,4,0,9,6,0,8,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113785
  decide +kernel

theorem step181630 : Forces 13 101 12 [1,4,0,0,6,9,8,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181631 : Forces 13 101 12 [1,4,11,0,6,9,8,0,2,0,7,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step181632 : Forces 13 101 12 [1,4,0,11,6,9,8,0,2,0,7,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step181633 : Forces 13 101 12 [1,4,0,0,6,9,8,11,2,0,7,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2)] ?_
  decide +kernel

theorem step181634 : Forces 13 101 12 [1,4,0,0,6,9,8,0,2,11,7,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step113786 : Forces 13 101 11 [1,4,0,0,6,9,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181631⟩, step181632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181633⟩, True.intro⟩, step181634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61093 : Forces 13 101 10 [1,4,0,0,6,9,8,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113786
  decide +kernel

theorem step61094 : Forces 13 101 10 [1,4,0,0,6,0,8,9,2,0,7,3] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40b51c992628f34518828c2),(334,p 0x19314918a40a51c992628d34518828c2),(333,p 0xc98a48c520990628d2c518828c2),(333,p 0x631818c6)] ?_
  decide +kernel

theorem step61095 : Forces 13 101 10 [1,4,0,0,6,0,8,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step28596 : Forces 13 101 9 [1,4,0,0,6,0,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61091⟩, step61092⟩, True.intro⟩, step61093⟩, True.intro⟩, step61094⟩, True.intro⟩, step61095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28597 : Forces 13 101 9 [1,4,0,0,6,0,0,8,2,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step28598 : Forces 13 101 9 [1,4,0,0,6,0,0,0,2,8,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13088 : Forces 13 101 8 [1,4,0,0,6,0,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step28592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28593⟩, step28594⟩, True.intro⟩, step28595⟩, step28596⟩, step28597⟩, True.intro⟩, step28598⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
