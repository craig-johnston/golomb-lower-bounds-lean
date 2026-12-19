import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20833 : Forces 13 101 8 [4,1,0,0,0,6,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20834 : Forces 13 101 8 [4,1,7,0,0,6,0,0,3,0,0,2] [] Required := by
  refine priced 8 [(1,p 0xcb2629255324e61e68a41852082102),(1,p 0x32529444739c294a)] ?_
  decide +kernel

theorem step20835 : Forces 13 101 8 [4,1,0,7,0,6,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2629265524e622394834618830c2),(416,p 0xcb2629255324e61e394824418820c2),(417,p 0xcb2629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step47727 : Forces 13 101 9 [4,1,0,0,7,6,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step47728 : Forces 13 101 9 [4,1,8,0,7,6,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step47729 : Forces 13 101 9 [4,1,0,8,7,6,0,0,3,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step47730 : Forces 13 101 9 [4,1,0,0,7,6,8,0,3,0,0,2] [] Required := by
  refine priced 10000 [(750,p 0x659314932520e250612828f34618828c2),(83,p 0x1964c524992838b1c318818c2),(334,p 0x6592d4912840b1c318818c2),(166,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step47731 : Forces 13 101 9 [4,1,0,0,7,6,0,8,3,0,0,2] [] Required := by
  refine priced 25 [(2,p 0x659314918a41528e612728f34618828c2),(1,p 0x65729490e73891c318818c2)] ?_
  decide +kernel

theorem step47732 : Forces 13 101 9 [4,1,0,0,7,6,0,0,3,8,0,2] [] Required := by
  refine priced 10000 [(526,p 0x64c5a862d265528e612728f34618830c2),(263,p 0x64c5a862d255120e60e728d24418818c2),(264,p 0x64c5a862d254f1ce60e728d1c318818c2),(263,p 0x64c5a862d24cf1ce60e728d1c318818c2),(263,p 0x3262d44cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step97708 : Forces 13 101 10 [4,1,0,0,7,6,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step97709 : Forces 13 101 10 [4,1,9,0,7,6,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97710 : Forces 13 101 10 [4,1,0,9,7,6,0,0,3,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x19314932a92730839439c834618828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step250718 : Forces 13 101 12 [4,1,0,0,7,6,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250719 : Forces 13 101 12 [4,1,11,0,7,6,9,0,3,0,8,2] [] Required := by
  refine priced 16 [(1,p 0xc98a499290712830941478c41862083102),(2,p 0xa94a4894202108),(1,p 0x54a5242108)] ?_
  decide +kernel

theorem step250720 : Forces 13 101 12 [4,1,0,11,7,6,9,0,3,0,8,2] [] Required := by
  refine priced 68 [(5,p 0x64c524c9483894184a0a34618828c2),(2,p 0x19314926420e24418818c2),(1,p 0x64c5244a101c318818c2)] ?_
  decide +kernel

theorem step250721 : Forces 13 101 12 [4,1,0,0,7,6,9,11,3,0,8,2] [] Required := by
  refine priced 9996 [(508,p 0x64c5246290314714a3113c718830c2),(848,p 0xc94a48b1c318818c2),(169,p 0x48e18c4)] ?_
  decide +kernel

theorem step250722 : Forces 13 101 12 [4,1,0,0,7,6,9,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step163667 : Forces 13 101 11 [4,1,0,0,7,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step250718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250719⟩, step250720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250721⟩, True.intro⟩, step250722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97711 : Forces 13 101 10 [4,1,0,0,7,6,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163667
  decide +kernel

theorem step97712 : Forces 13 101 10 [4,1,0,0,7,6,0,9,3,0,8,2] [] Required := by
  refine priced 40 [(1,p 0x19314918a41524e612728f34618828c2),(1,p 0x19314918a41524e612728f2c518828c2),(1,p 0x19314918a41524e612728d2c518828c2),(1,p 0x19314918a41324e610728d2c518828c2),(1,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step97713 : Forces 13 101 10 [4,1,0,0,7,6,0,0,3,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step47733 : Forces 13 101 9 [4,1,0,0,7,6,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step97708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97709⟩, step97710⟩, True.intro⟩, True.intro⟩, step97711⟩, step97712⟩, True.intro⟩, step97713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20836 : Forces 13 101 8 [4,1,0,0,7,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step47727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47728⟩, step47729⟩, True.intro⟩, True.intro⟩, step47730⟩, step47731⟩, True.intro⟩, step47732⟩, step47733⟩, True.intro⟩
  decide +kernel

theorem step47734 : Forces 13 101 9 [4,1,0,0,0,6,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step47735 : Forces 13 101 9 [4,1,8,0,0,6,7,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step47736 : Forces 13 101 9 [4,1,0,8,0,6,7,0,3,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step97714 : Forces 13 101 10 [4,1,0,0,8,6,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step97715 : Forces 13 101 10 [4,1,9,0,8,6,7,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step97716 : Forces 13 101 10 [4,1,0,9,8,6,7,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step97717 : Forces 13 101 10 [4,1,0,0,8,6,7,9,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step97718 : Forces 13 101 10 [4,1,0,0,8,6,7,0,3,9,0,2] [] Required := by
  refine priced 10001 [(93,p 0x3262d43169325a0e290612828f3c718830c2),(187,p 0x3262d43169325a0e290612828f34618828c2),(94,p 0x3262d4316932520e290612828f34618828c2),(374,p 0x19316a18b495250712830f2c518828c2),(747,p 0xc98b50c5a4990838b1c318818c2)] ?_
  decide +kernel

theorem step163668 : Forces 13 101 11 [4,1,0,0,8,6,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step163669 : Forces 13 101 11 [4,1,10,0,8,6,7,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163670 : Forces 13 101 11 [4,1,0,10,8,6,7,0,3,0,9,2] [] Required := by
  refine priced 33 [(2,p 0x64c524c9483894184a0a34618828c2),(1,p 0x32629254941c420c2c518820c2),(1,p 0x19314926420e1c318818c2)] ?_
  decide +kernel

theorem step163671 : Forces 13 101 11 [4,1,0,0,8,6,7,10,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step163672 : Forces 13 101 11 [4,1,0,0,8,6,7,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step97719 : Forces 13 101 10 [4,1,0,0,8,6,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step163668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163669⟩, step163670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163671⟩, True.intro⟩, step163672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47737 : Forces 13 101 9 [4,1,0,0,8,6,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step97714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97715⟩, step97716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97717⟩, True.intro⟩, step97718⟩, step97719⟩, True.intro⟩
  decide +kernel

theorem step47738 : Forces 13 101 9 [4,1,0,0,0,6,7,8,3,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step47739 : Forces 13 101 9 [4,1,0,0,0,6,7,0,3,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c4a0c44d24418820c2),(1250,p 0x64c5a862d24c941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step97720 : Forces 13 101 10 [4,1,0,0,0,6,7,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step97721 : Forces 13 101 10 [4,1,9,0,0,6,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97722 : Forces 13 101 10 [4,1,0,9,0,6,7,0,3,0,8,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492a4a0e25061e394824418820c2),(333,p 0x193149264a0e25061e394824418820c2),(333,p 0x193149264a0e21061e394824418820c2),(334,p 0x192949264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step250723 : Forces 13 101 12 [4,1,0,0,9,6,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431698 : Forces 13 101 15 [4,1,11,0,9,6,7,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431699 : Forces 13 101 15 [4,1,11,14,9,6,7,0,3,0,8,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step431700 : Forces 13 101 15 [4,1,11,0,9,6,7,14,3,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x19314914a40a51c78c41862082902),(4,p 0x54a5242108)] ?_
  decide +kernel

theorem step431701 : Forces 13 101 15 [4,1,11,0,9,6,7,0,3,14,8,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step403072 : Forces 13 101 14 [4,1,11,0,9,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step431698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431700⟩, True.intro⟩, step431701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347584 : Forces 13 101 13 [4,1,11,0,9,6,7,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step403072
  decide +kernel

theorem step250724 : Forces 13 101 12 [4,1,11,0,9,6,7,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step347584
  decide +kernel

theorem step250725 : Forces 13 101 12 [4,1,0,11,9,6,7,0,3,0,8,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524a948389418420a2c518820c2),(715,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step250726 : Forces 13 101 12 [4,1,0,0,9,6,7,11,3,0,8,2] [] Required := by
  refine priced 9996 [(508,p 0x64c5246290314714a3113c718830c2),(848,p 0xc94a48b1c318818c2),(169,p 0x48e18c4)] ?_
  decide +kernel

theorem step250727 : Forces 13 101 12 [4,1,0,0,9,6,7,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step163673 : Forces 13 101 11 [4,1,0,0,9,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step250723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250724⟩, step250725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250726⟩, True.intro⟩, step250727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97723 : Forces 13 101 10 [4,1,0,0,9,6,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163673
  decide +kernel

theorem step97724 : Forces 13 101 10 [4,1,0,0,0,6,7,9,3,0,8,2] [] Required := by
  refine priced 9999 [(333,p 0xc98a48c520628e4d12c518828c2),(167,p 0xc98a48c5205a8e4cf2c518828c2),(167,p 0xc98a48c5205a8e44f2c518828c2),(166,p 0xc98a48b520528e44f2c518828c2),(834,p 0x52942c91c318818c2)] ?_
  decide +kernel

theorem step97725 : Forces 13 101 10 [4,1,0,0,0,6,7,0,3,9,8,2] [] Required := by
  refine priced 10001 [(238,p 0x64c41c4a0c44f2c518828c2),(238,p 0x4c941c420c3cb24418818c2),(1191,p 0x264a0e3cb24418818c2),(238,p 0x264a0e3cb1c318818c2),(952,p 0x162108)] ?_
  decide +kernel

theorem step47740 : Forces 13 101 9 [4,1,0,0,0,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step97720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97721⟩, step97722⟩, step97723⟩, True.intro⟩, True.intro⟩, step97724⟩, True.intro⟩, step97725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20837 : Forces 13 101 8 [4,1,0,0,0,6,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step47734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47735⟩, step47736⟩, step47737⟩, True.intro⟩, True.intro⟩, step47738⟩, True.intro⟩, step47739⟩, step47740⟩, True.intro⟩
  decide +kernel

theorem step20838 : Forces 13 101 8 [4,1,0,0,0,6,0,7,3,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step20839 : Forces 13 101 8 [4,1,0,0,0,6,0,0,3,7,0,2] [] Required := by
  refine priced 10000 [(93,p 0xc98b50c5a4cb261cc54f34618830c2),(233,p 0xc98b50c5a4caa51cc4cf34618828c2),(497,p 0xc98b50c5a4aa641cc3cd24418820c2),(295,p 0xc98b50c5a4aa239cc3cd24418818c2),(155,p 0xc98b50c5a49a239cc3cd24418818c2),(171,p 0xc98b50c5a49a239cc3cb24418818c2),(78,p 0x64c5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step47741 : Forces 13 101 9 [4,1,0,0,0,6,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47742 : Forces 13 101 9 [4,1,8,0,0,6,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47743 : Forces 13 101 9 [4,1,0,8,0,6,0,0,3,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e39482c518820c2)] ?_
  decide +kernel

theorem step163674 : Forces 13 101 11 [4,1,0,0,8,6,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step163675 : Forces 13 101 11 [4,1,10,0,8,6,0,0,3,0,7,2] [] Required := by
  refine priced 10000 [(385,p 0x19314932992730839478c41862083102),(384,p 0x1931492a990730739468a41852082102),(1923,p 0xa94a4933c73982108),(385,p 0x39ce)] ?_
  decide +kernel

theorem step163676 : Forces 13 101 11 [4,1,0,10,8,6,0,0,3,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x19314932a92730939439c834618828c2),(1,p 0xc98a4934c739839ca24418818c2)] ?_
  decide +kernel

theorem step250728 : Forces 13 101 12 [4,1,0,0,8,6,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250729 : Forces 13 101 12 [4,1,11,0,8,6,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step347585 : Forces 13 101 13 [4,1,0,11,8,6,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347586 : Forces 13 101 13 [4,1,12,11,8,6,10,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step347587 : Forces 13 101 13 [4,1,0,11,8,6,10,12,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step347588 : Forces 13 101 13 [4,1,0,11,8,6,10,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step250730 : Forces 13 101 12 [4,1,0,11,8,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step347585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347587⟩, True.intro⟩, step347588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250731 : Forces 13 101 12 [4,1,0,0,8,6,10,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step250732 : Forces 13 101 12 [4,1,0,0,8,6,10,0,3,11,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step163677 : Forces 13 101 11 [4,1,0,0,8,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step250728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250729⟩, step250730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250731⟩, True.intro⟩, step250732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163678 : Forces 13 101 11 [4,1,0,0,8,6,0,10,3,0,7,2] [] Required := by
  refine priced 10003 [(351,p 0x19314918a41524e612728f34618828c2),(702,p 0x19314918a41324e610728d2c518820c2),(175,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step163679 : Forces 13 101 11 [4,1,0,0,8,6,0,0,3,10,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step97726 : Forces 13 101 10 [4,1,0,0,8,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step163674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163675⟩, step163676⟩, True.intro⟩, True.intro⟩, step163677⟩, step163678⟩, True.intro⟩, step163679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47744 : Forces 13 101 9 [4,1,0,0,8,6,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97726
  decide +kernel

theorem step163680 : Forces 13 101 11 [4,1,0,0,0,6,8,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step163681 : Forces 13 101 11 [4,1,10,0,0,6,8,0,3,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step163682 : Forces 13 101 11 [4,1,0,10,0,6,8,0,3,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step250733 : Forces 13 101 12 [4,1,0,0,10,6,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250734 : Forces 13 101 12 [4,1,11,0,10,6,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250735 : Forces 13 101 12 [4,1,0,11,10,6,8,0,3,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x32629254941c4a0c2c518820c2),(715,p 0x32629254941c4a0c24418820c2)] ?_
  decide +kernel

theorem step250736 : Forces 13 101 12 [4,1,0,0,10,6,8,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step250737 : Forces 13 101 12 [4,1,0,0,10,6,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step163683 : Forces 13 101 11 [4,1,0,0,10,6,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step250733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250734⟩, step250735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250736⟩, True.intro⟩, step250737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163684 : Forces 13 101 11 [4,1,0,0,0,6,8,10,3,0,7,2] [] Required := by
  refine priced 10000 [(133,p 0xc98a48c520528e4d134618830c2),(1067,p 0x64c524529044d24418820c2),(267,p 0x3252923cd24418820c2),(133,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163685 : Forces 13 101 11 [4,1,0,0,0,6,8,0,3,10,7,2] [] Required := by
  refine priced 10000 [(370,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step97727 : Forces 13 101 10 [4,1,0,0,0,6,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step163680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163681⟩, step163682⟩, step163683⟩, True.intro⟩, True.intro⟩, step163684⟩, True.intro⟩, step163685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47745 : Forces 13 101 9 [4,1,0,0,0,6,8,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97727
  decide +kernel

theorem step47746 : Forces 13 101 9 [4,1,0,0,0,6,0,8,3,0,7,2] [] Required := by
  refine priced 9998 [(438,p 0x32629231482a49cc4cf34618828c2),(182,p 0x32629231482a49cc4cd2c518820c2),(110,p 0x32629231482649cc3cd2c518820c2),(292,p 0x32629229482649cc3cd24418820c2),(109,p 0x32629229482641cc34d24418820c2)] ?_
  decide +kernel

theorem step47747 : Forces 13 101 9 [4,1,0,0,0,6,0,0,3,8,7,2] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20840 : Forces 13 101 8 [4,1,0,0,0,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step47741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47742⟩, step47743⟩, step47744⟩, True.intro⟩, step47745⟩, step47746⟩, True.intro⟩, step47747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9272 : Forces 13 101 7 [4,1,0,0,0,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step20833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20834⟩, step20835⟩, step20836⟩, True.intro⟩, step20837⟩, step20838⟩, True.intro⟩, step20839⟩, step20840⟩, True.intro⟩
  decide +kernel

end Pure13L101
