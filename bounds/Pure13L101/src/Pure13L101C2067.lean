import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20825 : Forces 13 101 8 [4,1,0,0,6,0,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20826 : Forces 13 101 8 [4,1,7,0,6,0,0,0,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262925534c831468a41852082902),(1,p 0x32a94a4913c63182108),(1,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step20827 : Forces 13 101 8 [4,1,0,7,6,0,0,0,3,0,0,2] [] Required := by
  refine priced 9997 [(357,p 0xcb262926554c8314398834618828c2),(357,p 0xcb262926554c831439882c518828c2),(357,p 0xcb2629255344731439882c518820c2),(358,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step47706 : Forces 13 101 9 [4,1,0,0,6,7,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step47707 : Forces 13 101 9 [4,1,8,0,6,7,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step47708 : Forces 13 101 9 [4,1,0,8,6,7,0,0,3,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step47709 : Forces 13 101 9 [4,1,0,0,6,7,8,0,3,0,0,2] [] Required := by
  refine priced 10000 [(750,p 0x659314932520e250612828f34618828c2),(83,p 0x1964c524992838b1c318818c2),(334,p 0x6592d4912840b1c318818c2),(166,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step47710 : Forces 13 101 9 [4,1,0,0,6,7,0,8,3,0,0,2] [] Required := by
  refine priced 25 [(2,p 0x659314918a41528e612728f34618828c2),(1,p 0x65729490e73891c318818c2)] ?_
  decide +kernel

theorem step47711 : Forces 13 101 9 [4,1,0,0,6,7,0,0,3,8,0,2] [] Required := by
  refine priced 10000 [(526,p 0x64c5a862d265528e612728f34618830c2),(263,p 0x64c5a862d255120e60e728d24418818c2),(264,p 0x64c5a862d254f1ce60e728d1c318818c2),(263,p 0x64c5a862d24cf1ce60e728d1c318818c2),(263,p 0x3262d44cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step97688 : Forces 13 101 10 [4,1,0,0,6,7,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step97689 : Forces 13 101 10 [4,1,9,0,6,7,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97690 : Forces 13 101 10 [4,1,0,9,6,7,0,0,3,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x19314932a92730839439c834618828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step250696 : Forces 13 101 12 [4,1,0,0,6,7,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250697 : Forces 13 101 12 [4,1,11,0,6,7,9,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step250698 : Forces 13 101 12 [4,1,0,11,6,7,9,0,3,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c524c9483894184a0a34618830c2)] ?_
  decide +kernel

theorem step250699 : Forces 13 101 12 [4,1,0,0,6,7,9,11,3,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x64c5246290294714a31134618830c2),(3,p 0x19314914a40d24418820c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step250700 : Forces 13 101 12 [4,1,0,0,6,7,9,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step163648 : Forces 13 101 11 [4,1,0,0,6,7,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step250696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250697⟩, step250698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250699⟩, True.intro⟩, step250700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97691 : Forces 13 101 10 [4,1,0,0,6,7,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163648
  decide +kernel

theorem step97692 : Forces 13 101 10 [4,1,0,0,6,7,0,9,3,0,8,2] [] Required := by
  refine priced 40 [(1,p 0x19314918a41524e612728f34618828c2),(1,p 0x19314918a41524e612728f2c518828c2),(1,p 0x19314918a41524e612728d2c518828c2),(1,p 0x19314918a41324e610728d2c518828c2),(1,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step97693 : Forces 13 101 10 [4,1,0,0,6,7,0,0,3,9,8,2] [] Required := by
  refine priced 10002 [(741,p 0x65320e610728f2c518828c2),(370,p 0x4d11ce60e728d1c318818c2),(741,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step47712 : Forces 13 101 9 [4,1,0,0,6,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step97688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97689⟩, step97690⟩, True.intro⟩, True.intro⟩, step97691⟩, step97692⟩, True.intro⟩, step97693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20828 : Forces 13 101 8 [4,1,0,0,6,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step47706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47707⟩, step47708⟩, True.intro⟩, True.intro⟩, step47709⟩, step47710⟩, True.intro⟩, step47711⟩, step47712⟩, True.intro⟩
  decide +kernel

theorem step47713 : Forces 13 101 9 [4,1,0,0,6,0,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47714 : Forces 13 101 9 [4,1,8,0,6,0,7,0,3,0,0,2] [] Required := by
  refine priced 10002 [(156,p 0x65931492a520e4c831478a41852082902),(469,p 0x65931492a520e4c831468a41852082902),(156,p 0x65931492a4a0e4c831468a41852082902),(313,p 0x65931492a4a0e44731468a41852082902),(1250,p 0xc94a508420318c),(468,p 0x64a528318c)] ?_
  decide +kernel

theorem step47715 : Forces 13 101 9 [4,1,0,8,6,0,7,0,3,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step97694 : Forces 13 101 10 [4,1,0,0,6,8,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step97695 : Forces 13 101 10 [4,1,9,0,6,8,7,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step97696 : Forces 13 101 10 [4,1,0,9,6,8,7,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step97697 : Forces 13 101 10 [4,1,0,0,6,8,7,9,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step97698 : Forces 13 101 10 [4,1,0,0,6,8,7,0,3,9,0,2] [] Required := by
  refine priced 10001 [(93,p 0x3262d43169325a0e290612828f3c718830c2),(187,p 0x3262d43169325a0e290612828f34618828c2),(94,p 0x3262d4316932520e290612828f34618828c2),(374,p 0x19316a18b495250712830f2c518828c2),(747,p 0xc98b50c5a4990838b1c318818c2)] ?_
  decide +kernel

theorem step163649 : Forces 13 101 11 [4,1,0,0,6,8,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step163650 : Forces 13 101 11 [4,1,10,0,6,8,7,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163651 : Forces 13 101 11 [4,1,0,10,6,8,7,0,3,0,9,2] [] Required := by
  refine priced 10001 [(192,p 0xc98a4992907148309414420834618830c2),(385,p 0x64c524c928389418420a34618828c2),(577,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step163652 : Forces 13 101 11 [4,1,0,0,6,8,7,10,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step163653 : Forces 13 101 11 [4,1,0,0,6,8,7,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step97699 : Forces 13 101 10 [4,1,0,0,6,8,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step163649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163650⟩, step163651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163652⟩, True.intro⟩, step163653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47716 : Forces 13 101 9 [4,1,0,0,6,8,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step97694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97695⟩, step97696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97697⟩, True.intro⟩, step97698⟩, step97699⟩, True.intro⟩
  decide +kernel

theorem step47717 : Forces 13 101 9 [4,1,0,0,6,0,7,8,3,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47718 : Forces 13 101 9 [4,1,0,0,6,0,7,0,3,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97700 : Forces 13 101 10 [4,1,0,0,6,0,7,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97701 : Forces 13 101 10 [4,1,9,0,6,0,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97702 : Forces 13 101 10 [4,1,0,9,6,0,7,0,3,0,8,2] [] Required := by
  refine priced 9997 [(238,p 0x19314932520e4c831439882c518828c2),(238,p 0x1931492a520e4c831439882c518828c2),(238,p 0x1931492a520e4c831439882c518820c2),(238,p 0x1931492a4a0e4c831439882c518820c2),(238,p 0x1931492a4a0e3c731439882c518820c2),(477,p 0x5294)] ?_
  decide +kernel

theorem step250701 : Forces 13 101 12 [4,1,0,0,6,9,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250702 : Forces 13 101 12 [4,1,11,0,6,9,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step250703 : Forces 13 101 12 [4,1,0,11,6,9,7,0,3,0,8,2] [] Required := by
  refine priced 10001 [(435,p 0x64c524c9483894184a0a34618828c2),(217,p 0x32629254941c4a0c2c518820c2),(218,p 0x32629254941c4a0c24418820c2),(434,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step250704 : Forces 13 101 12 [4,1,0,0,6,9,7,11,3,0,8,2] [] Required := by
  refine priced 9996 [(508,p 0x64c5246290314714a3113c718830c2),(848,p 0xc94a48b1c318818c2),(169,p 0x48e18c4)] ?_
  decide +kernel

theorem step250705 : Forces 13 101 12 [4,1,0,0,6,9,7,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step163654 : Forces 13 101 11 [4,1,0,0,6,9,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step250701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250702⟩, step250703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250704⟩, True.intro⟩, step250705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97703 : Forces 13 101 10 [4,1,0,0,6,9,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163654
  decide +kernel

theorem step97704 : Forces 13 101 10 [4,1,0,0,6,0,7,9,3,0,8,2] [] Required := by
  refine priced 40 [(1,p 0x19314918a40a51c992628f34618828c2),(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xc98a48c520990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step97705 : Forces 13 101 10 [4,1,0,0,6,0,7,0,3,9,8,2] [] Required := by
  refine priced 10001 [(238,p 0x64c41c990628f2c518828c2),(238,p 0x4c941c88e628b24418818c2),(1191,p 0x4c941c78e628b24418818c2),(238,p 0x4c941c78e628b1c318818c2),(952,p 0x63182108)] ?_
  decide +kernel

theorem step47719 : Forces 13 101 9 [4,1,0,0,6,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step97700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97701⟩, step97702⟩, True.intro⟩, step97703⟩, True.intro⟩, step97704⟩, True.intro⟩, step97705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20829 : Forces 13 101 8 [4,1,0,0,6,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step47713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47714⟩, step47715⟩, True.intro⟩, step47716⟩, True.intro⟩, step47717⟩, True.intro⟩, step47718⟩, step47719⟩, True.intro⟩
  decide +kernel

theorem step20830 : Forces 13 101 8 [4,1,0,0,6,0,0,7,3,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step20831 : Forces 13 101 8 [4,1,0,0,6,0,0,0,3,7,0,2] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa990628f34618828c2),(263,p 0xc98b50c5a4caa990628f2c518828c2),(527,p 0xc98b50c5a4aa678e628d24418820c2),(526,p 0xc98b50b5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step47720 : Forces 13 101 9 [4,1,0,0,6,0,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47721 : Forces 13 101 9 [4,1,8,0,6,0,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47722 : Forces 13 101 9 [4,1,0,8,6,0,0,0,3,0,7,2] [] Required := by
  refine priced 10001 [(857,p 0x3262926534c831439882c518828c2),(286,p 0x3262925533c731439882c518820c2),(143,p 0x54a52479a318a),(285,p 0x1e318c)] ?_
  decide +kernel

theorem step163655 : Forces 13 101 11 [4,1,0,0,6,8,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step347569 : Forces 13 101 13 [4,1,10,0,6,8,0,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step347570 : Forces 13 101 13 [4,1,10,12,6,8,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step403060 : Forces 13 101 14 [4,1,10,0,6,8,12,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403061 : Forces 13 101 14 [4,1,10,13,6,8,12,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step403062 : Forces 13 101 14 [4,1,10,0,6,8,12,13,3,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c78c41862082902),(1667,p 0x5294)] ?_
  decide +kernel

theorem step403063 : Forces 13 101 14 [4,1,10,0,6,8,12,0,3,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step347571 : Forces 13 101 13 [4,1,10,0,6,8,12,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step403060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403062⟩, True.intro⟩, step403063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347572 : Forces 13 101 13 [4,1,10,0,6,8,0,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347573 : Forces 13 101 13 [4,1,10,0,6,8,0,0,3,12,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step250706 : Forces 13 101 12 [4,1,10,0,6,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step347569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347570⟩, True.intro⟩, True.intro⟩, step347571⟩, step347572⟩, True.intro⟩, step347573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163656 : Forces 13 101 11 [4,1,10,0,6,8,0,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step250706
  decide +kernel

theorem step163657 : Forces 13 101 11 [4,1,0,10,6,8,0,0,3,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x19314932a92730939439c834618828c2),(1,p 0x1931492a990730739439c82c518820c2),(1,p 0xc98a49344739839ca1c318818c2)] ?_
  decide +kernel

theorem step250707 : Forces 13 101 12 [4,1,0,0,6,8,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403064 : Forces 13 101 14 [4,1,11,0,6,8,10,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403065 : Forces 13 101 14 [4,1,11,13,6,8,10,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step403066 : Forces 13 101 14 [4,1,11,0,6,8,10,13,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step403067 : Forces 13 101 14 [4,1,11,0,6,8,10,0,3,13,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step347574 : Forces 13 101 13 [4,1,11,0,6,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step403064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403066⟩, True.intro⟩, step403067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250708 : Forces 13 101 12 [4,1,11,0,6,8,10,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step347574
  decide +kernel

theorem step250709 : Forces 13 101 12 [4,1,0,11,6,8,10,0,3,0,7,2] [] Required := by
  refine priced 68 [(5,p 0x64c524c9483894184a0a34618828c2),(2,p 0x19314926420e24418818c2),(1,p 0x64c5244a101c318818c2)] ?_
  decide +kernel

theorem step250710 : Forces 13 101 12 [4,1,0,0,6,8,10,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step250711 : Forces 13 101 12 [4,1,0,0,6,8,10,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step163658 : Forces 13 101 11 [4,1,0,0,6,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step250707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250708⟩, step250709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250710⟩, True.intro⟩, step250711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163659 : Forces 13 101 11 [4,1,0,0,6,8,0,10,3,0,7,2] [] Required := by
  refine priced 10003 [(351,p 0x19314918a41524e612728f34618828c2),(702,p 0x19314918a41324e610728d2c518820c2),(175,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step163660 : Forces 13 101 11 [4,1,0,0,6,8,0,0,3,10,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step97706 : Forces 13 101 10 [4,1,0,0,6,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step163655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163656⟩, step163657⟩, True.intro⟩, True.intro⟩, step163658⟩, step163659⟩, True.intro⟩, step163660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47723 : Forces 13 101 9 [4,1,0,0,6,8,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97706
  decide +kernel

theorem step163661 : Forces 13 101 11 [4,1,0,0,6,0,8,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347575 : Forces 13 101 13 [4,1,10,0,6,0,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347576 : Forces 13 101 13 [4,1,10,12,6,0,8,0,3,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step403068 : Forces 13 101 14 [4,1,10,0,6,12,8,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403069 : Forces 13 101 14 [4,1,10,13,6,12,8,0,3,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e),(2857,p 0x4210)] ?_
  decide +kernel

theorem step431695 : Forces 13 101 15 [4,1,10,0,6,12,8,13,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431696 : Forces 13 101 15 [4,1,10,14,6,12,8,13,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step431697 : Forces 13 101 15 [4,1,10,0,6,12,8,13,3,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step403070 : Forces 13 101 14 [4,1,10,0,6,12,8,13,3,0,7,2] [] Required := by
  refine splitGap ?_ step431695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403071 : Forces 13 101 14 [4,1,10,0,6,12,8,0,3,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step347577 : Forces 13 101 13 [4,1,10,0,6,12,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step403068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403070⟩, True.intro⟩, step403071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347578 : Forces 13 101 13 [4,1,10,0,6,0,8,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347579 : Forces 13 101 13 [4,1,10,0,6,0,8,0,3,12,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step250712 : Forces 13 101 12 [4,1,10,0,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step347575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347576⟩, True.intro⟩, step347577⟩, True.intro⟩, step347578⟩, True.intro⟩, step347579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163662 : Forces 13 101 11 [4,1,10,0,6,0,8,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step250712
  decide +kernel

theorem step163663 : Forces 13 101 11 [4,1,0,10,6,0,8,0,3,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step250713 : Forces 13 101 12 [4,1,0,0,6,10,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250714 : Forces 13 101 12 [4,1,11,0,6,10,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step347580 : Forces 13 101 13 [4,1,0,11,6,10,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347581 : Forces 13 101 13 [4,1,12,11,6,10,8,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step347582 : Forces 13 101 13 [4,1,0,11,6,10,8,12,3,0,7,2] [] Required := by
  refine priced 10001 [(755,p 0x19314918a40a51c528c34618828c2),(188,p 0x64c524529024418818c2),(378,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step347583 : Forces 13 101 13 [4,1,0,11,6,10,8,0,3,12,7,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step250715 : Forces 13 101 12 [4,1,0,11,6,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step347580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347582⟩, True.intro⟩, step347583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250716 : Forces 13 101 12 [4,1,0,0,6,10,8,11,3,0,7,2] [] Required := by
  refine priced 10004 [(435,p 0x64c5246290294714a30f34618828c2),(435,p 0x326292314814a38f2c518828c2),(434,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step250717 : Forces 13 101 12 [4,1,0,0,6,10,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step163664 : Forces 13 101 11 [4,1,0,0,6,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step250713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250714⟩, step250715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250716⟩, True.intro⟩, step250717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163665 : Forces 13 101 11 [4,1,0,0,6,0,8,10,3,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40c51c992628f2c518828c2),(667,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step163666 : Forces 13 101 11 [4,1,0,0,6,0,8,0,3,10,7,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97707 : Forces 13 101 10 [4,1,0,0,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step163661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163662⟩, step163663⟩, True.intro⟩, step163664⟩, True.intro⟩, step163665⟩, True.intro⟩, step163666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47724 : Forces 13 101 9 [4,1,0,0,6,0,8,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97707
  decide +kernel

theorem step47725 : Forces 13 101 9 [4,1,0,0,6,0,0,8,3,0,7,2] [] Required := by
  refine priced 10002 [(253,p 0x32629231482a992628f34618828c2),(506,p 0x32629231482a992628d2c518828c2),(254,p 0x326292314826990628d2c518828c2),(126,p 0x294a1e68c62891c318818c2),(127,p 0x318c)] ?_
  decide +kernel

theorem step47726 : Forces 13 101 9 [4,1,0,0,6,0,0,0,3,8,7,2] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20832 : Forces 13 101 8 [4,1,0,0,6,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step47720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47721⟩, step47722⟩, True.intro⟩, step47723⟩, step47724⟩, step47725⟩, True.intro⟩, step47726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9271 : Forces 13 101 7 [4,1,0,0,6,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step20825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20826⟩, step20827⟩, True.intro⟩, step20828⟩, step20829⟩, step20830⟩, True.intro⟩, step20831⟩, step20832⟩, True.intro⟩
  decide +kernel

end Pure13L101
