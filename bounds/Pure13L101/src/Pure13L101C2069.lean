import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20841 : Forces 13 101 8 [4,1,0,0,0,0,6,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20842 : Forces 13 101 8 [4,1,7,0,0,0,6,0,3,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0xcb2629254a41c9a268a41852082902),(555,p 0xcb2629254941c89e58a41852082102),(1111,p 0xc94a5084207962108),(556,p 0x32529421081a294a)] ?_
  decide +kernel

theorem step20843 : Forces 13 101 8 [4,1,0,7,0,0,6,0,3,0,0,2] [] Required := by
  refine priced 9999 [(370,p 0xcb262925ca41c9a239482c518828c2),(371,p 0xcb2629254a41c99e39482c518828c2),(185,p 0xcb2629254a41c99e394824418820c2),(370,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step47748 : Forces 13 101 9 [4,1,0,0,7,0,6,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47749 : Forces 13 101 9 [4,1,8,0,7,0,6,0,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x65931492a520e4c731468a41852082902),(1,p 0x1954a5244a103c63142108),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step47750 : Forces 13 101 9 [4,1,0,8,7,0,6,0,3,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step97728 : Forces 13 101 10 [4,1,0,0,7,8,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step97729 : Forces 13 101 10 [4,1,9,0,7,8,6,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step97730 : Forces 13 101 10 [4,1,0,9,7,8,6,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step97731 : Forces 13 101 10 [4,1,0,0,7,8,6,9,3,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step97732 : Forces 13 101 10 [4,1,0,0,7,8,6,0,3,9,0,2] [] Required := by
  refine priced 10001 [(93,p 0x3262d43169325a0e290612828f3c718830c2),(187,p 0x3262d43169325a0e290612828f34618828c2),(94,p 0x3262d4316932520e290612828f34618828c2),(374,p 0x19316a18b495250712830f2c518828c2),(747,p 0xc98b50c5a4990838b1c318818c2)] ?_
  decide +kernel

theorem step163686 : Forces 13 101 11 [4,1,0,0,7,8,6,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step163687 : Forces 13 101 11 [4,1,10,0,7,8,6,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163688 : Forces 13 101 11 [4,1,0,10,7,8,6,0,3,0,9,2] [] Required := by
  refine priced 16 [(1,p 0x64c524c9483894184a0a34618828c2),(1,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step163689 : Forces 13 101 11 [4,1,0,0,7,8,6,10,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step163690 : Forces 13 101 11 [4,1,0,0,7,8,6,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step97733 : Forces 13 101 10 [4,1,0,0,7,8,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step163686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163687⟩, step163688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163689⟩, True.intro⟩, step163690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47751 : Forces 13 101 9 [4,1,0,0,7,8,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step97728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97729⟩, step97730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97731⟩, True.intro⟩, step97732⟩, step97733⟩, True.intro⟩
  decide +kernel

theorem step47752 : Forces 13 101 9 [4,1,0,0,7,0,6,8,3,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47753 : Forces 13 101 9 [4,1,0,0,7,0,6,0,3,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97734 : Forces 13 101 10 [4,1,0,0,7,0,6,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97735 : Forces 13 101 10 [4,1,9,0,7,0,6,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97736 : Forces 13 101 10 [4,1,0,9,7,0,6,0,3,0,8,2] [] Required := by
  refine priced 9997 [(238,p 0x19314932520e4c831439882c518828c2),(238,p 0x1931492a520e4c831439882c518828c2),(238,p 0x1931492a520e4c831439882c518820c2),(238,p 0x1931492a4a0e4c831439882c518820c2),(238,p 0x1931492a4a0e3c731439882c518820c2),(477,p 0x5294)] ?_
  decide +kernel

theorem step250738 : Forces 13 101 12 [4,1,0,0,7,9,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250739 : Forces 13 101 12 [4,1,11,0,7,9,6,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250740 : Forces 13 101 12 [4,1,0,11,7,9,6,0,3,0,8,2] [] Required := by
  refine priced 10003 [(714,p 0x32629254941c4a0c2c518820c2),(715,p 0x32629254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step250741 : Forces 13 101 12 [4,1,0,0,7,9,6,11,3,0,8,2] [] Required := by
  refine priced 9996 [(508,p 0x64c5246290314714a3113c718830c2),(848,p 0xc94a48b1c318818c2),(169,p 0x48e18c4)] ?_
  decide +kernel

theorem step250742 : Forces 13 101 12 [4,1,0,0,7,9,6,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step163691 : Forces 13 101 11 [4,1,0,0,7,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step250738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250739⟩, step250740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250741⟩, True.intro⟩, step250742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97737 : Forces 13 101 10 [4,1,0,0,7,9,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163691
  decide +kernel

theorem step97738 : Forces 13 101 10 [4,1,0,0,7,0,6,9,3,0,8,2] [] Required := by
  refine priced 40 [(1,p 0x19314918a40a51c992628f34618828c2),(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xc98a48c520990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step97739 : Forces 13 101 10 [4,1,0,0,7,0,6,0,3,9,8,2] [] Required := by
  refine priced 10001 [(238,p 0x64c41c990628f2c518828c2),(238,p 0x4c941c88e628b24418818c2),(1191,p 0x4c941c78e628b24418818c2),(238,p 0x4c941c78e628b1c318818c2),(952,p 0x63182108)] ?_
  decide +kernel

theorem step47754 : Forces 13 101 9 [4,1,0,0,7,0,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step97734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97735⟩, step97736⟩, True.intro⟩, step97737⟩, True.intro⟩, step97738⟩, True.intro⟩, step97739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20844 : Forces 13 101 8 [4,1,0,0,7,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step47748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47749⟩, step47750⟩, True.intro⟩, step47751⟩, True.intro⟩, step47752⟩, True.intro⟩, step47753⟩, step47754⟩, True.intro⟩
  decide +kernel

theorem step47755 : Forces 13 101 9 [4,1,0,0,0,7,6,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step47756 : Forces 13 101 9 [4,1,8,0,0,7,6,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step47757 : Forces 13 101 9 [4,1,0,8,0,7,6,0,3,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step97740 : Forces 13 101 10 [4,1,0,0,8,7,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step97741 : Forces 13 101 10 [4,1,9,0,8,7,6,0,3,0,0,2] [] Required := by
  refine priced 9999 [(769,p 0x32c98a497290712830941478c41862082902),(769,p 0x32a94a4884202108),(770,p 0x64a5284210),(769,p 0x325294)] ?_
  decide +kernel

theorem step97742 : Forces 13 101 10 [4,1,0,9,8,7,6,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step97743 : Forces 13 101 10 [4,1,0,0,8,7,6,9,3,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step97744 : Forces 13 101 10 [4,1,0,0,8,7,6,0,3,9,0,2] [] Required := by
  refine priced 10001 [(93,p 0x3262d43169325a0e290612828f3c718830c2),(187,p 0x3262d43169325a0e290612828f34618828c2),(94,p 0x3262d4316932520e290612828f34618828c2),(374,p 0x19316a18b495250712830f2c518828c2),(747,p 0xc98b50c5a4990838b1c318818c2)] ?_
  decide +kernel

theorem step163692 : Forces 13 101 11 [4,1,0,0,8,7,6,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step163693 : Forces 13 101 11 [4,1,10,0,8,7,6,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163694 : Forces 13 101 11 [4,1,0,10,8,7,6,0,3,0,9,2] [] Required := by
  refine priced 16 [(1,p 0x64c524c9483894184a0a34618828c2),(1,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step163695 : Forces 13 101 11 [4,1,0,0,8,7,6,10,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step163696 : Forces 13 101 11 [4,1,0,0,8,7,6,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step97745 : Forces 13 101 10 [4,1,0,0,8,7,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step163692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163693⟩, step163694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163695⟩, True.intro⟩, step163696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47758 : Forces 13 101 9 [4,1,0,0,8,7,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step97740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97741⟩, step97742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97743⟩, True.intro⟩, step97744⟩, step97745⟩, True.intro⟩
  decide +kernel

theorem step47759 : Forces 13 101 9 [4,1,0,0,0,7,6,8,3,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step47760 : Forces 13 101 9 [4,1,0,0,0,7,6,0,3,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c4a0c44d24418820c2),(1250,p 0x64c5a862d24c941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step97746 : Forces 13 101 10 [4,1,0,0,0,7,6,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step97747 : Forces 13 101 10 [4,1,9,0,0,7,6,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97748 : Forces 13 101 10 [4,1,0,9,0,7,6,0,3,0,8,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492a4a0e25061e394824418820c2),(333,p 0x193149264a0e25061e394824418820c2),(333,p 0x193149264a0e21061e394824418820c2),(334,p 0x192949264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step250743 : Forces 13 101 12 [4,1,0,0,9,7,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250744 : Forces 13 101 12 [4,1,11,0,9,7,6,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250745 : Forces 13 101 12 [4,1,0,11,9,7,6,0,3,0,8,2] [] Required := by
  refine priced 10003 [(714,p 0x32629254941c4a0c2c518820c2),(715,p 0x32629254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step250746 : Forces 13 101 12 [4,1,0,0,9,7,6,11,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250747 : Forces 13 101 12 [4,1,0,0,9,7,6,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step163697 : Forces 13 101 11 [4,1,0,0,9,7,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step250743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250744⟩, step250745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250746⟩, True.intro⟩, step250747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97749 : Forces 13 101 10 [4,1,0,0,9,7,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163697
  decide +kernel

theorem step97750 : Forces 13 101 10 [4,1,0,0,0,7,6,9,3,0,8,2] [] Required := by
  refine priced 5001 [(78,p 0xc98a48c520528e4d134618828c2),(469,p 0x64c524629044d2c518820c2),(78,p 0x2c91c318818c2),(78,p 0x1648e18c4)] ?_
  decide +kernel

theorem step97751 : Forces 13 101 10 [4,1,0,0,0,7,6,0,3,9,8,2] [] Required := by
  refine priced 10001 [(238,p 0x64c41c4a0c44f2c518828c2),(238,p 0x4c941c420c3cb24418818c2),(1191,p 0x264a0e3cb24418818c2),(238,p 0x264a0e3cb1c318818c2),(952,p 0x162108)] ?_
  decide +kernel

theorem step47761 : Forces 13 101 9 [4,1,0,0,0,7,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step97746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97747⟩, step97748⟩, step97749⟩, True.intro⟩, True.intro⟩, step97750⟩, True.intro⟩, step97751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20845 : Forces 13 101 8 [4,1,0,0,0,7,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step47755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47756⟩, step47757⟩, step47758⟩, True.intro⟩, True.intro⟩, step47759⟩, True.intro⟩, step47760⟩, step47761⟩, True.intro⟩
  decide +kernel

theorem step20846 : Forces 13 101 8 [4,1,0,0,0,0,6,7,3,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

theorem step20847 : Forces 13 101 8 [4,1,0,0,0,0,6,0,3,7,0,2] [] Required := by
  refine priced 10002 [(365,p 0xc98b50c5a4a9483913cf2c518828c2),(572,p 0xc98b50c5a4a9483913cf24418820c2),(313,p 0xc98b50c5a4a9483913cb24418820c2),(313,p 0xc98b50c5a4990838f3cb1c318818c2),(156,p 0x64c5a8890838f3c91c318818c2)] ?_
  decide +kernel

theorem step47762 : Forces 13 101 9 [4,1,0,0,0,0,6,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47763 : Forces 13 101 9 [4,1,8,0,0,0,6,0,3,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47764 : Forces 13 101 9 [4,1,0,8,0,0,6,0,3,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x32629254a41c99e39482c518820c2)] ?_
  decide +kernel

theorem step163698 : Forces 13 101 11 [4,1,0,0,8,0,6,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347589 : Forces 13 101 13 [4,1,10,0,8,0,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347590 : Forces 13 101 13 [4,1,10,12,8,0,6,0,3,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step403073 : Forces 13 101 14 [4,1,10,0,8,12,6,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403074 : Forces 13 101 14 [4,1,10,13,8,12,6,0,3,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step431702 : Forces 13 101 15 [4,1,10,0,8,12,6,13,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431703 : Forces 13 101 15 [4,1,10,14,8,12,6,13,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step431704 : Forces 13 101 15 [4,1,10,0,8,12,6,13,3,14,7,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step403075 : Forces 13 101 14 [4,1,10,0,8,12,6,13,3,0,7,2] [] Required := by
  refine splitGap ?_ step431702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403076 : Forces 13 101 14 [4,1,10,0,8,12,6,0,3,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step347591 : Forces 13 101 13 [4,1,10,0,8,12,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step403073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403075⟩, True.intro⟩, step403076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347592 : Forces 13 101 13 [4,1,10,0,8,0,6,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347593 : Forces 13 101 13 [4,1,10,0,8,0,6,0,3,12,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step250748 : Forces 13 101 12 [4,1,10,0,8,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step347589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347590⟩, True.intro⟩, step347591⟩, True.intro⟩, step347592⟩, True.intro⟩, step347593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163699 : Forces 13 101 11 [4,1,10,0,8,0,6,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step250748
  decide +kernel

theorem step163700 : Forces 13 101 11 [4,1,0,10,8,0,6,0,3,0,7,2] [] Required := by
  refine priced 10004 [(426,p 0x19314932520e4c831439882c518828c2),(638,p 0x1931492a4a0e4c731439882c518820c2),(213,p 0x193149264a0e3c7314318824418818c2)] ?_
  decide +kernel

theorem step250749 : Forces 13 101 12 [4,1,0,0,8,10,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250750 : Forces 13 101 12 [4,1,11,0,8,10,6,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step347594 : Forces 13 101 13 [4,1,0,11,8,10,6,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347595 : Forces 13 101 13 [4,1,12,11,8,10,6,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step347596 : Forces 13 101 13 [4,1,0,11,8,10,6,12,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step347597 : Forces 13 101 13 [4,1,0,11,8,10,6,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step250751 : Forces 13 101 12 [4,1,0,11,8,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step347594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347596⟩, True.intro⟩, step347597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250752 : Forces 13 101 12 [4,1,0,0,8,10,6,11,3,0,7,2] [] Required := by
  refine priced 10004 [(435,p 0x64c5246290294714a30f34618828c2),(435,p 0x326292314814a38f2c518828c2),(434,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step250753 : Forces 13 101 12 [4,1,0,0,8,10,6,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step163701 : Forces 13 101 11 [4,1,0,0,8,10,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step250749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250750⟩, step250751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250752⟩, True.intro⟩, step250753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163702 : Forces 13 101 11 [4,1,0,0,8,0,6,10,3,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40c51c992628f2c518828c2),(667,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step163703 : Forces 13 101 11 [4,1,0,0,8,0,6,0,3,10,7,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97752 : Forces 13 101 10 [4,1,0,0,8,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step163698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163699⟩, step163700⟩, True.intro⟩, step163701⟩, True.intro⟩, step163702⟩, True.intro⟩, step163703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47765 : Forces 13 101 9 [4,1,0,0,8,0,6,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97752
  decide +kernel

theorem step163704 : Forces 13 101 11 [4,1,0,0,0,8,6,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step163705 : Forces 13 101 11 [4,1,10,0,0,8,6,0,3,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step163706 : Forces 13 101 11 [4,1,0,10,0,8,6,0,3,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step250754 : Forces 13 101 12 [4,1,0,0,10,8,6,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403077 : Forces 13 101 14 [4,1,11,0,10,8,6,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403078 : Forces 13 101 14 [4,1,11,13,10,8,6,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step403079 : Forces 13 101 14 [4,1,11,0,10,8,6,13,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step403080 : Forces 13 101 14 [4,1,11,0,10,8,6,0,3,13,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step347598 : Forces 13 101 13 [4,1,11,0,10,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step403077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403079⟩, True.intro⟩, step403080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250755 : Forces 13 101 12 [4,1,11,0,10,8,6,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step347598
  decide +kernel

theorem step250756 : Forces 13 101 12 [4,1,0,11,10,8,6,0,3,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x32629254941c4a0c2c518820c2),(715,p 0x32629254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step250757 : Forces 13 101 12 [4,1,0,0,10,8,6,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step250758 : Forces 13 101 12 [4,1,0,0,10,8,6,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step163707 : Forces 13 101 11 [4,1,0,0,10,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step250754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250755⟩, step250756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250757⟩, True.intro⟩, step250758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163708 : Forces 13 101 11 [4,1,0,0,0,8,6,10,3,0,7,2] [] Required := by
  refine priced 10000 [(133,p 0xc98a48c520528e4d134618830c2),(1067,p 0x64c524529044d24418820c2),(267,p 0x3252923cd24418820c2),(133,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163709 : Forces 13 101 11 [4,1,0,0,0,8,6,0,3,10,7,2] [] Required := by
  refine priced 10000 [(370,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step97753 : Forces 13 101 10 [4,1,0,0,0,8,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step163704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163705⟩, step163706⟩, step163707⟩, True.intro⟩, True.intro⟩, step163708⟩, True.intro⟩, step163709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47766 : Forces 13 101 9 [4,1,0,0,0,8,6,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97753
  decide +kernel

theorem step47767 : Forces 13 101 9 [4,1,0,0,0,0,6,8,3,0,7,2] [] Required := by
  refine priced 99 [(1,p 0x326292314818a3954d12c518828c2),(8,p 0x326292314814a39344f2c518828c2),(6,p 0x14a50f2c91c318818c2),(1,p 0x7962108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step47768 : Forces 13 101 9 [4,1,0,0,0,0,6,0,3,8,7,2] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20848 : Forces 13 101 8 [4,1,0,0,0,0,6,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step47762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47763⟩, step47764⟩, step47765⟩, step47766⟩, True.intro⟩, step47767⟩, True.intro⟩, step47768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9273 : Forces 13 101 7 [4,1,0,0,0,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step20841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20842⟩, step20843⟩, step20844⟩, step20845⟩, True.intro⟩, step20846⟩, True.intro⟩, step20847⟩, step20848⟩, True.intro⟩
  decide +kernel

theorem step9274 : Forces 13 101 7 [4,1,0,0,0,0,0,6,3,0,0,2] [] Required := by
  refine priced 10001 [(119,p 0x1964c52462906554d334618830c2),(60,p 0x1964c52462905534cf34618830c2),(758,p 0x1964c524629055344d2c518828c2),(90,p 0xcae52924d134b24418820c2),(163,p 0x62d63cd2c91c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9275 : Forces 13 101 7 [4,1,0,0,0,0,0,0,3,6,0,2] [] Required := by
  refine priced 10003 [(33,p 0x19316a18b49955344f34618830c2),(228,p 0x19316a18b49755344f2c518828c2),(195,p 0x19316a18b4955513cd2c518828c2),(98,p 0x19316a18b4954d13cd2c518820c2),(749,p 0x19316a18b4954d13cd24418818c2),(98,p 0x19316a18b49544f3cd24418818c2),(260,p 0x19316a16b4933cf34b1c318818c2),(33,p 0x79a294a)] ?_
  decide +kernel

theorem step20849 : Forces 13 101 8 [4,1,0,0,0,0,0,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step20850 : Forces 13 101 8 [4,1,7,0,0,0,0,0,3,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20851 : Forces 13 101 8 [4,1,0,7,0,0,0,0,3,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x64c524caa99e39482c518828c2),(1,p 0x64c524ca699e39482c518820c2),(2,p 0x64c524aa699e39482c518820c2),(1,p 0x318c)] ?_
  decide +kernel

end Pure13L101
