import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28634 : Forces 13 101 9 [1,4,7,0,0,0,6,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step28635 : Forces 13 101 9 [1,4,7,8,0,0,6,0,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step61150 : Forces 13 101 10 [1,4,7,0,8,0,6,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61151 : Forces 13 101 10 [1,4,7,9,8,0,6,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step113823 : Forces 13 101 11 [1,4,7,0,8,9,6,0,2,0,0,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step113824 : Forces 13 101 11 [1,4,7,10,8,9,6,0,2,0,0,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step113825 : Forces 13 101 11 [1,4,7,0,8,9,6,10,2,0,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step113826 : Forces 13 101 11 [1,4,7,0,8,9,6,0,2,10,0,3] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step408742 : Forces 13 101 15 [1,4,7,0,8,9,6,0,2,0,10,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408743 : Forces 13 101 15 [1,4,7,14,8,9,6,0,2,0,10,3] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step408744 : Forces 13 101 15 [1,4,7,0,8,9,6,14,2,0,10,3] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40a51c78c41852082902),(834,p 0x54a5242108)] ?_
  decide +kernel

theorem step408745 : Forces 13 101 15 [1,4,7,0,8,9,6,0,2,14,10,3] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step358592 : Forces 13 101 14 [1,4,7,0,8,9,6,0,2,0,10,3] [] Required := by
  refine splitGap ?_ step408742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408744⟩, True.intro⟩, step408745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269493 : Forces 13 101 13 [1,4,7,0,8,9,6,0,2,0,10,3] [] Required := by
  refine advance 10 12 ?_ step358592
  decide +kernel

theorem step181666 : Forces 13 101 12 [1,4,7,0,8,9,6,0,2,0,10,3] [] Required := by
  refine advance 0 3 ?_ step269493
  decide +kernel

theorem step113827 : Forces 13 101 11 [1,4,7,0,8,9,6,0,2,0,10,3] [] Required := by
  refine advance 1 3 ?_ step181666
  decide +kernel

theorem step61152 : Forces 13 101 10 [1,4,7,0,8,9,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step113823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113825⟩, True.intro⟩, step113826⟩, step113827⟩, True.intro⟩
  decide +kernel

theorem step61153 : Forces 13 101 10 [1,4,7,0,8,0,6,9,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step61154 : Forces 13 101 10 [1,4,7,0,8,0,6,0,2,9,0,3] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step61155 : Forces 13 101 10 [1,4,7,0,8,0,6,0,2,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28636 : Forces 13 101 9 [1,4,7,0,8,0,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61151⟩, True.intro⟩, step61152⟩, True.intro⟩, step61153⟩, True.intro⟩, step61154⟩, step61155⟩, True.intro⟩
  decide +kernel

theorem step61156 : Forces 13 101 10 [1,4,7,0,0,8,6,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step61157 : Forces 13 101 10 [1,4,7,9,0,8,6,0,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb262924c941c420c3c52902946),(1,p 0xcb252924c941c420c3c52902946)] ?_
  decide +kernel

theorem step61158 : Forces 13 101 10 [1,4,7,0,9,8,6,0,2,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x1964c524a92838941868a41852082902),(2,p 0x32a94a4894202108),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step61159 : Forces 13 101 10 [1,4,7,0,0,8,6,9,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step61160 : Forces 13 101 10 [1,4,7,0,0,8,6,0,2,9,0,3] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step61161 : Forces 13 101 10 [1,4,7,0,0,8,6,0,2,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28637 : Forces 13 101 9 [1,4,7,0,0,8,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61157⟩, step61158⟩, True.intro⟩, True.intro⟩, step61159⟩, True.intro⟩, step61160⟩, step61161⟩, True.intro⟩
  decide +kernel

theorem step28638 : Forces 13 101 9 [1,4,7,0,0,0,6,8,2,0,0,3] [] Required := by
  refine priced 2 [(1,p 0x65529491e5922106)] ?_
  decide +kernel

theorem step28639 : Forces 13 101 9 [1,4,7,0,0,0,6,0,2,8,0,3] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c99e58a41842082102),(555,p 0x64c5a862d254941c79e58a41842082102),(556,p 0x64c5a862d254941c79e58841842082102),(555,p 0x6962108)] ?_
  decide +kernel

theorem step28640 : Forces 13 101 9 [1,4,7,0,0,0,6,0,2,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step13098 : Forces 13 101 8 [1,4,7,0,0,0,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28635⟩, step28636⟩, step28637⟩, True.intro⟩, step28638⟩, True.intro⟩, step28639⟩, step28640⟩, True.intro⟩
  decide +kernel

theorem step13099 : Forces 13 101 8 [1,4,0,7,0,0,6,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629254a41c99e39482c518828c2),(1,p 0xcb2629254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step28641 : Forces 13 101 9 [1,4,0,0,7,0,6,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61162 : Forces 13 101 10 [1,4,8,0,7,0,6,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61163 : Forces 13 101 10 [1,4,8,9,7,0,6,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step113828 : Forces 13 101 11 [1,4,8,0,7,9,6,0,2,0,0,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step113829 : Forces 13 101 11 [1,4,8,10,7,9,6,0,2,0,0,3] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step113830 : Forces 13 101 11 [1,4,8,0,7,9,6,10,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step113831 : Forces 13 101 11 [1,4,8,0,7,9,6,0,2,10,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step113832 : Forces 13 101 11 [1,4,8,0,7,9,6,0,2,0,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step61164 : Forces 13 101 10 [1,4,8,0,7,9,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step113828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113830⟩, True.intro⟩, step113831⟩, step113832⟩, True.intro⟩
  decide +kernel

theorem step61165 : Forces 13 101 10 [1,4,8,0,7,0,6,9,2,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step61166 : Forces 13 101 10 [1,4,8,0,7,0,6,0,2,9,0,3] [] Required := by
  refine priced 10002 [(952,p 0x3262d431692a520e4c731468a41852082902),(477,p 0xc98b50c5a4a92838f1cc5162106),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step61167 : Forces 13 101 10 [1,4,8,0,7,0,6,0,2,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28642 : Forces 13 101 9 [1,4,8,0,7,0,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61163⟩, True.intro⟩, step61164⟩, True.intro⟩, step61165⟩, True.intro⟩, step61166⟩, step61167⟩, True.intro⟩
  decide +kernel

theorem step28643 : Forces 13 101 9 [1,4,0,8,7,0,6,0,2,0,0,3] [] Required := by
  refine priced 10001 [(106,p 0x659314932620e54931441883c618830c2),(320,p 0x659314932520e4c831439882c518828c2),(319,p 0x65931492a520e4c731439882c518828c2),(319,p 0x65931492a4a0e4c731439882c518828c2),(319,p 0x1954a524318c)] ?_
  decide +kernel

theorem step61168 : Forces 13 101 10 [1,4,0,0,7,8,6,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61169 : Forces 13 101 10 [1,4,9,0,7,8,6,0,2,0,0,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step61170 : Forces 13 101 10 [1,4,0,9,7,8,6,0,2,0,0,3] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step61171 : Forces 13 101 10 [1,4,0,0,7,8,6,9,2,0,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step113833 : Forces 13 101 11 [1,4,0,0,7,8,6,0,2,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step113834 : Forces 13 101 11 [1,4,10,0,7,8,6,0,2,9,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step113835 : Forces 13 101 11 [1,4,0,10,7,8,6,0,2,9,0,3] [] Required := by
  refine priced 10001 [(435,p 0xc98b50c5a4c9483894184a0a34618828c2),(217,p 0x64c5a862d254941c4a0c2c518820c2),(218,p 0x64c5a862d254941c4a0c24418820c2),(434,p 0x3262d43169264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step113836 : Forces 13 101 11 [1,4,0,0,7,8,6,10,2,9,0,3] [] Required := by
  refine collision 4 7 7 10 21 ?_
  decide +kernel

theorem step113837 : Forces 13 101 11 [1,4,0,0,7,8,6,0,2,9,10,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step61172 : Forces 13 101 10 [1,4,0,0,7,8,6,0,2,9,0,3] [] Required := by
  refine splitGap ?_ step113833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113834⟩, step113835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113836⟩, True.intro⟩, True.intro⟩, step113837⟩, True.intro⟩
  decide +kernel

theorem step113838 : Forces 13 101 11 [1,4,0,0,7,8,6,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113839 : Forces 13 101 11 [1,4,10,0,7,8,6,0,2,0,9,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step113840 : Forces 13 101 11 [1,4,0,10,7,8,6,0,2,0,9,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113841 : Forces 13 101 11 [1,4,0,0,7,8,6,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113842 : Forces 13 101 11 [1,4,0,0,7,8,6,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61173 : Forces 13 101 10 [1,4,0,0,7,8,6,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step113838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113839⟩, step113840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113841⟩, True.intro⟩, step113842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28644 : Forces 13 101 9 [1,4,0,0,7,8,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61169⟩, step61170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61171⟩, True.intro⟩, step61172⟩, step61173⟩, True.intro⟩
  decide +kernel

theorem step28645 : Forces 13 101 9 [1,4,0,0,7,0,6,8,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step28646 : Forces 13 101 9 [1,4,0,0,7,0,6,0,2,8,0,3] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c98e628f2c518828c2),(185,p 0x64c5a862d254941c78e628d24418820c2),(370,p 0x64c5a862d254941c78e628d24418818c2),(185,p 0x64c5a862d254941c78e628b24418818c2),(371,p 0x64c5a862d254941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step61174 : Forces 13 101 10 [1,4,0,0,7,0,6,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step113843 : Forces 13 101 11 [1,4,9,0,7,0,6,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step113844 : Forces 13 101 11 [1,4,9,10,7,0,6,0,2,0,8,3] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4c73143188),(370,p 0xc98a49325071e318a),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step269494 : Forces 13 101 13 [1,4,9,0,7,10,6,0,2,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269495 : Forces 13 101 13 [1,4,9,12,7,10,6,0,2,0,8,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step269496 : Forces 13 101 13 [1,4,9,0,7,10,6,12,2,0,8,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269497 : Forces 13 101 13 [1,4,9,0,7,10,6,0,2,12,8,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step181667 : Forces 13 101 12 [1,4,9,0,7,10,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step269494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269496⟩, True.intro⟩, step269497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113845 : Forces 13 101 11 [1,4,9,0,7,10,6,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step181667
  decide +kernel

theorem step113846 : Forces 13 101 11 [1,4,9,0,7,0,6,10,2,0,8,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c831468a41852082902),(527,p 0x64c52462904c831468a41852082902),(526,p 0x63182108),(1053,p 0x318c)] ?_
  decide +kernel

theorem step113847 : Forces 13 101 11 [1,4,9,0,7,0,6,0,2,10,8,3] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step61175 : Forces 13 101 10 [1,4,9,0,7,0,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113844⟩, True.intro⟩, step113845⟩, True.intro⟩, step113846⟩, True.intro⟩, step113847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113848 : Forces 13 101 11 [1,4,0,9,7,0,6,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113849 : Forces 13 101 11 [1,4,10,9,7,0,6,0,2,0,8,3] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4c73143188),(370,p 0xc98a49325071e318a),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step113850 : Forces 13 101 11 [1,4,0,9,7,10,6,0,2,0,8,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step113851 : Forces 13 101 11 [1,4,0,9,7,0,6,10,2,0,8,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step113852 : Forces 13 101 11 [1,4,0,9,7,0,6,0,2,10,8,3] [] Required := by
  refine priced 9 [(1,p 0x2e520e4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step61176 : Forces 13 101 10 [1,4,0,9,7,0,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113849⟩, True.intro⟩, True.intro⟩, step113850⟩, True.intro⟩, step113851⟩, True.intro⟩, step113852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113853 : Forces 13 101 11 [1,4,0,0,7,9,6,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113854 : Forces 13 101 11 [1,4,10,0,7,9,6,0,2,0,8,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step269498 : Forces 13 101 13 [1,4,0,10,7,9,6,0,2,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269499 : Forces 13 101 13 [1,4,12,10,7,9,6,0,2,0,8,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step269500 : Forces 13 101 13 [1,4,0,10,7,9,6,12,2,0,8,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269501 : Forces 13 101 13 [1,4,0,10,7,9,6,0,2,12,8,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step181668 : Forces 13 101 12 [1,4,0,10,7,9,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step269498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269500⟩, True.intro⟩, step269501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113855 : Forces 13 101 11 [1,4,0,10,7,9,6,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step181668
  decide +kernel

theorem step113856 : Forces 13 101 11 [1,4,0,0,7,9,6,10,2,0,8,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step113857 : Forces 13 101 11 [1,4,0,0,7,9,6,0,2,10,8,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step61177 : Forces 13 101 10 [1,4,0,0,7,9,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113854⟩, step113855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113856⟩, True.intro⟩, step113857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61178 : Forces 13 101 10 [1,4,0,0,7,0,6,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61179 : Forces 13 101 10 [1,4,0,0,7,0,6,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28647 : Forces 13 101 9 [1,4,0,0,7,0,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61175⟩, step61176⟩, True.intro⟩, step61177⟩, True.intro⟩, step61178⟩, True.intro⟩, step61179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13100 : Forces 13 101 8 [1,4,0,0,7,0,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28642⟩, step28643⟩, True.intro⟩, step28644⟩, True.intro⟩, step28645⟩, True.intro⟩, step28646⟩, step28647⟩, True.intro⟩
  decide +kernel

theorem step28648 : Forces 13 101 9 [1,4,0,0,0,7,6,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step28649 : Forces 13 101 9 [1,4,8,0,0,7,6,0,2,0,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step28650 : Forces 13 101 9 [1,4,0,8,0,7,6,0,2,0,0,3] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61180 : Forces 13 101 10 [1,4,0,0,8,7,6,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61181 : Forces 13 101 10 [1,4,9,0,8,7,6,0,2,0,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61182 : Forces 13 101 10 [1,4,0,9,8,7,6,0,2,0,0,3] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step61183 : Forces 13 101 10 [1,4,0,0,8,7,6,9,2,0,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step61184 : Forces 13 101 10 [1,4,0,0,8,7,6,0,2,9,0,3] [] Required := by
  refine priced 50 [(3,p 0x19316a18b495290712830f2c418820c2),(2,p 0x19316a18b495250712830f2c418820c2),(3,p 0xc98b50c5a4992838b24318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step113858 : Forces 13 101 11 [1,4,0,0,8,7,6,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113859 : Forces 13 101 11 [1,4,10,0,8,7,6,0,2,0,9,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step113860 : Forces 13 101 11 [1,4,0,10,8,7,6,0,2,0,9,3] [] Required := by
  refine priced 9997 [(171,p 0xc98a499310718830a4144a083c718838c2),(85,p 0xc98a49931071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step113861 : Forces 13 101 11 [1,4,0,0,8,7,6,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113862 : Forces 13 101 11 [1,4,0,0,8,7,6,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61185 : Forces 13 101 10 [1,4,0,0,8,7,6,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step113858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113859⟩, step113860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113861⟩, True.intro⟩, step113862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28651 : Forces 13 101 9 [1,4,0,0,8,7,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61181⟩, step61182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61183⟩, True.intro⟩, step61184⟩, step61185⟩, True.intro⟩
  decide +kernel

theorem step28652 : Forces 13 101 9 [1,4,0,0,0,7,6,8,2,0,0,3] [] Required := by
  refine priced 10000 [(435,p 0x32c98a48c520528e4cf34618828c2),(217,p 0x1964c52452903cd2c518820c2),(218,p 0x1964c52452903cd24418820c2),(434,p 0xcb262923cb24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step28653 : Forces 13 101 9 [1,4,0,0,0,7,6,0,2,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c3cd24418820c2),(834,p 0x3262d431692a4a0e3cd24418820c2)] ?_
  decide +kernel

theorem step61186 : Forces 13 101 10 [1,4,0,0,0,7,6,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61187 : Forces 13 101 10 [1,4,9,0,0,7,6,0,2,0,8,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61188 : Forces 13 101 10 [1,4,0,9,0,7,6,0,2,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step113863 : Forces 13 101 11 [1,4,0,0,9,7,6,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269502 : Forces 13 101 13 [1,4,10,0,9,7,6,0,2,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269503 : Forces 13 101 13 [1,4,10,12,9,7,6,0,2,0,8,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step269504 : Forces 13 101 13 [1,4,10,0,9,7,6,12,2,0,8,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269505 : Forces 13 101 13 [1,4,10,0,9,7,6,0,2,12,8,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step181669 : Forces 13 101 12 [1,4,10,0,9,7,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step269502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269504⟩, True.intro⟩, step269505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113864 : Forces 13 101 11 [1,4,10,0,9,7,6,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step181669
  decide +kernel

theorem step113865 : Forces 13 101 11 [1,4,0,10,9,7,6,0,2,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113866 : Forces 13 101 11 [1,4,0,0,9,7,6,10,2,0,8,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step113867 : Forces 13 101 11 [1,4,0,0,9,7,6,0,2,10,8,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step61189 : Forces 13 101 10 [1,4,0,0,9,7,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113864⟩, step113865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113866⟩, True.intro⟩, step113867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61190 : Forces 13 101 10 [1,4,0,0,0,7,6,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61191 : Forces 13 101 10 [1,4,0,0,0,7,6,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28654 : Forces 13 101 9 [1,4,0,0,0,7,6,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61187⟩, step61188⟩, step61189⟩, True.intro⟩, True.intro⟩, step61190⟩, True.intro⟩, step61191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13101 : Forces 13 101 8 [1,4,0,0,0,7,6,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28649⟩, step28650⟩, step28651⟩, True.intro⟩, True.intro⟩, step28652⟩, True.intro⟩, step28653⟩, step28654⟩, True.intro⟩
  decide +kernel

theorem step13102 : Forces 13 101 8 [1,4,0,0,0,0,6,7,2,0,0,3] [] Required := by
  refine priced 10003 [(194,p 0xcb26292314818a3954d13c518828c2),(583,p 0xcb26292314818a3934cf2c518828c2),(485,p 0xc94a5112c91c318818c2),(388,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step13103 : Forces 13 101 8 [1,4,0,0,0,0,6,0,2,7,0,3] [] Required := by
  refine priced 10002 [(417,p 0xc98b50c5a4a9483933cf2c518828c2),(139,p 0xc98b50c5a4a9483933cf2c418820c2),(277,p 0xc98b50c5a4a9483913cd2c418820c2),(278,p 0xc98b50c5a499283913cd24418820c2),(556,p 0xc98b50c5a4992838f3cb1c318818c2)] ?_
  decide +kernel

end Pure13L101
