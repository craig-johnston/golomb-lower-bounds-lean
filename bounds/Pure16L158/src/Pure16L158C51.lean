import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2985 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7d92d282e51cc4cf34618830c2),(4,p 0x7df6d92d282a49cc44f34518828c2),(4,p 0x7d95d729282641cc3cb24418820c2),(2,p 0x6575494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step2986 : Forces 16 158 11 [1,3,10,0,0,6,0,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step2987 : Forces 16 158 11 [1,3,0,10,0,6,0,8,0,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(326,p 0x3efbec96941728e626414834618830c2),(217,p 0x3efb6b96941524e622394834518828c2),(109,p 0x3edaeb94941324e61e314824418820c2),(218,p 0x3edaeb94941320e61a314824418820c2),(108,p 0x3ecaeb94941320e61a314824418820c2),(218,p 0x3ecaeb94941120e61a314824418820c2),(217,p 0x2e5294)] ?_
  decide +kernel

theorem step2988 : Forces 16 158 11 [1,3,0,0,10,6,0,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step2989 : Forces 16 158 11 [1,3,0,0,0,6,10,8,0,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step6684 : Forces 16 158 12 [1,3,0,0,0,6,0,8,10,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62922d482e51cc4cf34618830c2),(4,p 0x3efb662922d482a49cc44f34518828c2),(4,p 0x3ecae5a9229482641cc3cb24418820c2),(2,p 0x195ca52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6685 : Forces 16 158 12 [1,3,11,0,0,6,0,8,10,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6686 : Forces 16 158 12 [1,3,0,11,0,6,0,8,10,0,0,0,9,5,2] [] Required := by
  refine priced 10001 [(167,p 0x1f7df314916a41728e626414834618830c2),(111,p 0x1f7df314916a41728e626394834618830c2),(166,p 0x1f7dd314916a41528e626394834618830c2),(56,p 0x1f7db314916a41524e622394834518828c2),(111,p 0x1f7d92d4916a41324e62231482c418820c2),(556,p 0x1f6572d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6687 : Forces 16 158 12 [1,3,0,0,11,6,0,8,10,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(70,p 0x1f7df354918a41728e612729134618830c2),(211,p 0x1f7df314916a41728e612729134618830c2),(23,p 0x1f7df314916a41528e612729134618830c2),(47,p 0x1f7df314916a41528e612728f34618830c2),(304,p 0x1f7dd314916a41528e612728f34618830c2),(94,p 0x1f7592d4914a41324e610728d24418820c2),(93,p 0xfb2b94a48a520890730b1c318818c2),(433,p 0x657294a0e73891c318818c2)] ?_
  decide +kernel

theorem step6688 : Forces 16 158 12 [1,3,0,0,0,6,11,8,10,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1f7df314918a40b51c528c4d134618830c2),(322,p 0xfbed98a48b520528e44f34518828c2),(323,p 0x7d95cb52452903cb24418820c2),(322,p 0xcae52942c91c318818c2)] ?_
  decide +kernel

theorem step6689 : Forces 16 158 12 [1,3,0,0,0,6,0,8,10,11,0,0,9,5,2] [] Required := by
  refine priced 10006 [(152,p 0x1f7cf5a86ad231682e51cc4d134618830c2),(151,p 0x1f7cf5a86ad231682e51cc4cf34618830c2),(152,p 0x1f7cf5a862d231682e51cc4cf34618830c2),(454,p 0xfb25ad42d692641cc3cd24418820c2),(152,p 0xfb25ad42d692241cc34d24418820c2),(151,p 0x6572d6a2239cc3491c318818c2),(152,p 0x64b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step12128 : Forces 16 158 13 [1,3,0,0,0,6,0,8,10,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12129 : Forces 16 158 13 [1,3,12,0,0,6,0,8,10,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12130 : Forces 16 158 13 [1,3,0,12,0,6,0,8,10,0,11,0,9,5,2] [] Required := by
  refine priced 10003 [(385,p 0xf9ec59f314916a41728e626414834618830c2),(128,p 0xf9ec59b314916a41528e622394834618830c2),(384,p 0xf9ac5972d4914a41320e61a314824418820c2),(257,p 0xf98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12131 : Forces 16 158 13 [1,3,0,0,12,6,0,8,10,0,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step12132 : Forces 16 158 13 [1,3,0,0,0,6,12,8,10,0,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step12133 : Forces 16 158 13 [1,3,0,0,0,6,0,8,10,12,11,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12134 : Forces 16 158 13 [1,3,0,0,0,6,0,8,10,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6690 : Forces 16 158 12 [1,3,0,0,0,6,0,8,10,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step12128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12129⟩, step12130⟩, step12131⟩, True.intro⟩, step12132⟩, True.intro⟩, True.intro⟩, step12133⟩, True.intro⟩, step12134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6691 : Forces 16 158 12 [1,3,0,0,0,6,0,8,10,0,0,11,9,5,2] [] Required := by
  refine priced 10001 [(319,p 0xfba62922d482a51cc4d134618830c2),(53,p 0xfb25a9229482649cc44d24418820c2),(373,p 0xfb25a9229482641cc3cd24418820c2),(53,p 0xdae529229482641cc3cd24418820c2),(106,p 0xcae529229482641cc3cd24318818c2),(639,p 0xcae529229482239cc34b24318818c2),(106,p 0xcae529229482239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2990 : Forces 16 158 11 [1,3,0,0,0,6,0,8,10,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step6684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6685⟩, step6686⟩, step6687⟩, True.intro⟩, step6688⟩, True.intro⟩, True.intro⟩, step6689⟩, step6690⟩, step6691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6692 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,10,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6693 : Forces 16 158 12 [1,3,11,0,0,6,0,8,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6694 : Forces 16 158 12 [1,3,0,11,0,6,0,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622414834618830c2),(277,p 0x1f64b5a8b94941320e61e314824418820c2),(278,p 0x1f64b5a8b94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step6695 : Forces 16 158 12 [1,3,0,0,11,6,0,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 9999 [(142,p 0x1f7cf5a8c96941728e612729134618830c2),(142,p 0x1f7cf5a8c96941728e612728f34618830c2),(283,p 0x1f7cf5a8c96941528e612728f34618830c2),(142,p 0x1f7cd5a8c96941528e612728f34618830c2),(142,p 0x1f64b5a8a94941120e60e728b1c318818c2),(355,p 0x325ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step6696 : Forces 16 158 12 [1,3,0,0,0,6,11,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 10001 [(500,p 0x1f7cf5a8c96940b49c524c45134618830c2),(29,p 0x1f7cd5a8b96940a49c4a4c44f2c418820c2),(59,p 0xfb662d45ca4a04a4e44d24418820c2),(59,p 0xfb662d45ca4a04a4e3cd24418820c2),(59,p 0xfb25ad45ca4a04a4e3cd24418820c2),(206,p 0xfb25ad45ca4a04a4e3cb24418820c2),(59,p 0xfb25ad454a4a04a4e3cb24418820c2),(382,p 0x6d72d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step6697 : Forces 16 158 12 [1,3,0,0,0,6,0,8,11,10,0,0,9,5,2] [] Required := by
  refine priced 9996 [(444,p 0x1f7cf5a86ad231682e51cc4d134618830c2),(223,p 0xfb25ad42d692641cc3cd24418820c2),(333,p 0xfb25ad42d692641cc34d24418820c2),(111,p 0x6d72d6a2239cc3491c318818c2),(111,p 0x6572d6a1e39cc3491c318818c2),(222,p 0x64b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step12135 : Forces 16 158 13 [1,3,0,0,0,6,0,8,0,10,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5192d282e51cc4cf34618830c2),(4,p 0x1f3d8b1ac5192d282a49cc44f34518828c2),(4,p 0xf98c59729282641cc3cb24418820c2),(2,p 0x18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step12136 : Forces 16 158 13 [1,3,12,0,0,6,0,8,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12137 : Forces 16 158 13 [1,3,0,12,0,6,0,8,0,10,11,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ec58f628c96941728e622414834618830c2),(555,p 0x7cc62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step12138 : Forces 16 158 13 [1,3,0,0,12,6,0,8,0,10,11,0,9,5,2] [] Required := by
  refine priced 10003 [(180,p 0xf9ec58f628c96941528e612729134618830c2),(451,p 0xf9ec58f628c96941528e612728f34618830c2),(90,p 0xf9ec58d628b96941524e610728f34618830c2),(450,p 0x6b185494a088e73091c318818c2),(270,p 0x4a52)] ?_
  decide +kernel

theorem step12139 : Forces 16 158 13 [1,3,0,0,0,6,12,8,0,10,11,0,9,5,2] [] Required := by
  refine priced 10000 [(533,p 0xf9ec58f628c96940b49c524c45134618830c2),(267,p 0xf9ec58c628b96940a49c4a4c44d24418820c2),(267,p 0x318c2a4a503491c318818c2),(400,p 0xc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step12140 : Forces 16 158 13 [1,3,0,0,0,6,0,8,12,10,11,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12141 : Forces 16 158 13 [1,3,0,0,0,6,0,8,0,10,11,12,9,5,2] [] Required := by
  refine collision 9 11 11 13 21 ?_
  decide +kernel

theorem step6698 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step12135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12136⟩, step12137⟩, step12138⟩, True.intro⟩, step12139⟩, True.intro⟩, step12140⟩, True.intro⟩, True.intro⟩, step12141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6699 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,10,0,11,9,5,2] [] Required := by
  refine priced 9997 [(90,p 0xf9eb5192d282e51cc4d134618830c2),(270,p 0xf9eb5192d282e51cc4cf34618830c2),(90,p 0xf9eb5192d282a51cc44f34618830c2),(271,p 0xe98b51729282641cc3cd24418820c2),(360,p 0xc96b51529282241cc3cd24418820c2),(270,p 0xc96b51529282239cc3491c318818c2)] ?_
  decide +kernel

theorem step2991 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step6692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6693⟩, step6694⟩, step6695⟩, True.intro⟩, step6696⟩, True.intro⟩, step6697⟩, True.intro⟩, step6698⟩, step6699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6700 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,0,10,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d282e51cc4cf34618830c2),(4,p 0x3e7b166d92d282a49cc44f34518828c2),(4,p 0x3e63165d729282641cc3cb24418820c2),(2,p 0x63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6701 : Forces 16 158 12 [1,3,11,0,0,6,0,8,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6702 : Forces 16 158 12 [1,3,0,11,0,6,0,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1f3d8b3ec96941728e626414834618830c2),(218,p 0x1f3d8b3ec96941728e622414834618830c2),(72,p 0x1f3d8b36b96941524e622394834618830c2),(145,p 0x1f358b2eb94941320e61e314824418820c2),(218,p 0x1f358b2eb94941320e61a314824418820c2),(289,p 0x1f318b2eb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step6703 : Forces 16 158 12 [1,3,0,0,11,6,0,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(498,p 0x1f3d8b3ec96941728e612728f34618830c2),(199,p 0x1f3d8b3ac96941524e612728f34618830c2),(99,p 0x1f3d8b2eb94941324e610728d24418820c2),(100,p 0x18c6154c94a088e73091c318818c2),(199,p 0x631855325280e73891c318818c2),(49,p 0x18c61525290e73891c318818c2)] ?_
  decide +kernel

theorem step6704 : Forces 16 158 12 [1,3,0,0,0,6,11,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1f3d8b3ec96940b49c524c4d134618830c2),(537,p 0x1f3d8b32b94940949c4a4c44d24418820c2),(968,p 0xc630ba64a503491c318818c2),(107,p 0x94a42108)] ?_
  decide +kernel

theorem step12142 : Forces 16 158 13 [1,3,0,0,0,6,0,8,11,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12143 : Forces 16 158 13 [1,3,12,0,0,6,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step17329 : Forces 16 158 14 [1,3,0,12,0,6,0,8,11,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17330 : Forces 16 158 14 [1,3,13,12,0,6,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17331 : Forces 16 158 14 [1,3,0,12,13,6,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step17332 : Forces 16 158 14 [1,3,0,12,0,6,13,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step17333 : Forces 16 158 14 [1,3,0,12,0,6,0,8,11,13,10,0,9,5,2] [] Required := by
  refine priced 10003 [(192,p 0x7cf62c7b14358918c41728e626414834618830c2),(193,p 0x3e7b163d8a18c49728e626414834618830c2),(128,p 0x3e7b16358a18c49528e622394834618830c2),(641,p 0xf98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step17334 : Forces 16 158 14 [1,3,0,12,0,6,0,8,11,0,10,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12144 : Forces 16 158 13 [1,3,0,12,0,6,0,8,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17330⟩, True.intro⟩, step17331⟩, True.intro⟩, step17332⟩, True.intro⟩, True.intro⟩, step17333⟩, True.intro⟩, step17334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12145 : Forces 16 158 13 [1,3,0,0,12,6,0,8,11,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(184,p 0xf9ec59f314916a41728e612729134618830c2),(245,p 0xf9ec59f314916a41728e612728f34618830c2),(184,p 0xf9ec59d314916a41528e612728f34618830c2),(62,p 0xf9ec59b314916a41524e610728f34518828c2),(123,p 0xf9ec5992d4914a41324e610728d24418820c2),(429,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step12146 : Forces 16 158 13 [1,3,0,0,0,6,12,8,11,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(250,p 0xf9ec59f3d4918a40b51c5a8c5533c718838c2),(250,p 0x3e7b165cb5245a9044d2c418820c2),(250,p 0x3e6b165cb52452903cd24418820c2),(417,p 0x3e63165cb52452903cb24418820c2),(166,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step12147 : Forces 16 158 13 [1,3,0,0,0,6,0,8,11,12,10,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12148 : Forces 16 158 13 [1,3,0,0,0,6,0,8,11,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6705 : Forces 16 158 12 [1,3,0,0,0,6,0,8,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12143⟩, step12144⟩, step12145⟩, True.intro⟩, step12146⟩, True.intro⟩, True.intro⟩, step12147⟩, True.intro⟩, step12148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12149 : Forces 16 158 13 [1,3,0,0,0,6,0,8,0,11,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5192d282e51cc4cf34618830c2),(4,p 0x1f3d8b1ac5192d282a49cc44f34518828c2),(4,p 0xf98c59729282641cc3cb24418820c2),(2,p 0x18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step12150 : Forces 16 158 13 [1,3,12,0,0,6,0,8,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12151 : Forces 16 158 13 [1,3,0,12,0,6,0,8,0,11,10,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ec58f628c96941728e622414834618830c2),(555,p 0x7cc62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step12152 : Forces 16 158 13 [1,3,0,0,12,6,0,8,0,11,10,0,9,5,2] [] Required := by
  refine priced 10003 [(180,p 0xf9ec58f628c96941528e612729134618830c2),(451,p 0xf9ec58f628c96941528e612728f34618830c2),(90,p 0xf9ec58d628b96941524e610728f34618830c2),(450,p 0x6b185494a088e73091c318818c2),(270,p 0x4a52)] ?_
  decide +kernel

theorem step12153 : Forces 16 158 13 [1,3,0,0,0,6,12,8,0,11,10,0,9,5,2] [] Required := by
  refine priced 10000 [(533,p 0xf9ec58f628c96940b49c524c45134618830c2),(267,p 0xf9ec58c628b96940a49c4a4c44d24418820c2),(267,p 0x318c2a4a503491c318818c2),(400,p 0xc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step12154 : Forces 16 158 13 [1,3,0,0,0,6,0,8,12,11,10,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12155 : Forces 16 158 13 [1,3,0,0,0,6,0,8,0,11,10,12,9,5,2] [] Required := by
  refine collision 9 11 11 13 21 ?_
  decide +kernel

theorem step6706 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12150⟩, step12151⟩, step12152⟩, True.intro⟩, step12153⟩, True.intro⟩, step12154⟩, True.intro⟩, True.intro⟩, step12155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6707 : Forces 16 158 12 [1,3,0,0,0,6,0,8,0,0,10,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d92d282e51cc4cf34618830c2),(4,p 0x6d92d282a49cc44f34518828c2),(4,p 0x5d729282641cc3cb24418820c2),(2,p 0x5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step2992 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step6700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6701⟩, step6702⟩, step6703⟩, True.intro⟩, step6704⟩, True.intro⟩, step6705⟩, step6706⟩, True.intro⟩, step6707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2993 : Forces 16 158 11 [1,3,0,0,0,6,0,8,0,0,0,10,9,5,2] [] Required := by
  refine priced 10001 [(154,p 0x1f7dd31282a51cc4d134618830c2),(21,p 0x1f7dd31282a51cc4cf34618830c2),(154,p 0x1f7d72d282a51cc4cf34618830c2),(285,p 0x1f65729282641cc44d24418820c2),(88,p 0x1b5d529282641cc44d24418820c2),(285,p 0x1b5d529282641cc3cd24418820c2),(526,p 0x195d529282239cc34b24318818c2)] ?_
  decide +kernel

theorem step1308 : Forces 16 158 10 [1,3,0,0,0,6,0,8,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step2985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2986⟩, step2987⟩, step2988⟩, True.intro⟩, step2989⟩, True.intro⟩, step2990⟩, step2991⟩, step2992⟩, step2993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1309 : Forces 16 158 10 [1,3,0,0,0,6,0,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524bae51cc4cf34618830c2),(4,p 0x1f7df6cc524baa49cc44f34518828c2),(4,p 0x1f7d95cb524aa641cc3cb24418820c2),(2,p 0x1f657294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step2994 : Forces 16 158 11 [1,3,9,0,0,6,0,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925d728e62678c41862083102),(4,p 0xfbefb662925d524e62278c41852082902),(4,p 0xfbecae5a9255320e61e58841842082102),(2,p 0xfb2b94a5111ce7162108)] ?_
  decide +kernel

theorem step2995 : Forces 16 158 11 [1,3,9,10,0,6,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7df7df354932b94731320a40e51872883942),(28,p 0x7df7df314932b9473131ca40e51872883942),(15,p 0x7df7df31492eb9473131ca40e51872883942),(36,p 0x7df7df31492eb9473131ca40c51862883142),(12,p 0x7df7df31492eb9473111ca40c51862883142),(43,p 0x7df7db31492eb9473111ca40c51862883142),(130,p 0x7df7db31492ea9273111ca40c51862883142),(24,p 0x7df7db31492ea92731118a40c51862883142),(131,p 0x7df7db31492ea92731118a40c51852882942),(185,p 0x7df6d92d492a990730f14a40a51852882942),(130,p 0xfbecb25a9255320e61e2948),(24,p 0xfb6cb25a9255320e61e2948),(131,p 0xfb6cae5a9255320e61e2948),(370,p 0x3edb2b94a493447398314a),(1103,p 0x36cae529444739c294a)] ?_
  decide +kernel

theorem step2996 : Forces 16 158 11 [1,3,9,0,10,6,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(482,p 0x7df7df31492eb94730939478c41862083102),(241,p 0x7df7d931492ea94730939478c41862083102),(602,p 0x3ecae529444739c2108),(241,p 0x366318294a2239ce)] ?_
  decide +kernel

theorem step2997 : Forces 16 158 11 [1,3,9,0,0,6,10,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x36cae52942108162108)] ?_
  decide +kernel

theorem step2998 : Forces 16 158 11 [1,3,9,0,0,6,0,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(28,p 0x7df7dd314918a41728e62678c41862083102),(166,p 0x7df7db314918a41728e62678c41862083102),(556,p 0x7df7d9314916a41524e62268c41852082902),(28,p 0x7df6d92d4914a41324e61e58841842082102),(278,p 0x7df6572d4914a41320e61a58841842082102),(111,p 0x3ecb2b94a4911ce61a2108),(277,p 0x3ecaea94a48f1ce61a2108)] ?_
  decide +kernel

theorem step2999 : Forces 16 158 11 [1,3,9,0,0,6,0,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10005 [(139,p 0x7df7cf5a86ad265728e62678c41862083102),(35,p 0x7df7cf5a862d25d528e62278c41862083102),(382,p 0x7df7cd5a862d25d528e62278c41862083102),(486,p 0x7df64c5a85ad255320e61e58841842082102),(208,p 0x3ecae5ad44cf1ce61a2108),(139,p 0x3ecae5ad444f1ce61a2108)] ?_
  decide +kernel

theorem step6708 : Forces 16 158 12 [1,3,9,0,0,6,0,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step6709 : Forces 16 158 12 [1,3,9,11,0,6,0,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 9998 [(446,p 0x3ef9ec59931492ea9273111ca40c51862883142),(268,p 0x7df318b2e5a9255320e61e3148),(268,p 0x7df318b2e5a9255320e61e2948),(268,p 0x7db318b2e5a9255120e61a2948),(223,p 0x1f6cc62cb96a4933c7398314a),(268,p 0x1f64c62cb96a4933c7398314a)] ?_
  decide +kernel

theorem step6710 : Forces 16 158 12 [1,3,9,0,11,6,0,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3ef9ec59f31492eb94730939478c41862083102),(185,p 0x3ef9ec59931492ea92730939478c41862083102),(185,p 0x1f318c14a5133c73982108),(185,p 0x7cc630529444739c2108),(185,p 0x3e6318294a2239ce)] ?_
  decide +kernel

theorem step19896 : Forces 16 158 15 [1,3,9,0,0,6,11,0,8,0,10,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step19897 : Forces 16 158 15 [1,3,9,14,0,6,11,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf62cc98a497290712830f1ca40c51862883142),(555,p 0x3ef98c5972d492a4a0e21061e2948),(556,p 0x7d9318b2e5a924c841c314a)] ?_
  decide +kernel

theorem step19898 : Forces 16 158 15 [1,3,9,0,14,6,11,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1f7cf62cd98a497290714830941478c41862083102),(715,p 0x1f64c62cb94a4894202108)] ?_
  decide +kernel

theorem step19899 : Forces 16 158 15 [1,3,9,0,0,6,11,14,8,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(435,p 0x1f7cf62cd98a48b5205a8e29462678c41862083102),(869,p 0x7df318b2e5a9229481e58841842082102),(435,p 0xd98c60a528294a)] ?_
  decide +kernel

theorem step19900 : Forces 16 158 15 [1,3,9,0,0,6,11,0,8,14,10,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(119,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(238,p 0x3ed98c59321071a48841842082102),(715,p 0xfb263164c841c6922106)] ?_
  decide +kernel

theorem step21835 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,0,10,14,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed59f31492e5a0e29062678c41862083102),(4,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(4,p 0xf9ed6172d492a4a0e21061e58841842082102),(2,p 0xf6b452942108162108)] ?_
  decide +kernel

theorem step21836 : Forces 16 158 16 [1,3,9,15,0,6,11,0,8,0,10,14,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step21837 : Forces 16 158 16 [1,3,9,0,15,6,11,0,8,0,10,14,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xf9ed60f6acd98a497290712830841478c41862083102),(2308,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step21838 : Forces 16 158 16 [1,3,9,0,0,6,11,15,8,0,10,14,0,5,2] [] Required := by
  refine priced 9996 [(169,p 0xf9ed60f6acd98a48b5205a8e29462678c41862083102),(339,p 0xf9ed60f6acd98a48b520528e29462678c41862083102),(678,p 0x3e7b5835ab325a9229481e58841842082102),(170,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step23717 : Forces 16 158 17 [1,3,9,0,0,6,11,0,8,15,10,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e29062678c41862083102),(4,p 0x7cf6b07b5635aa2e520e25062278c41852082902),(4,p 0x1f3dac2a4a0e21061e58841842082102),(2,p 0x7b5a2108162108)] ?_
  decide +kernel

theorem step23718 : Forces 16 158 17 [1,3,9,16,0,6,11,0,8,15,10,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step23719 : Forces 16 158 17 [1,3,9,0,16,6,11,0,8,15,10,14,0,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step23720 : Forces 16 158 17 [1,3,9,0,0,6,11,16,8,15,10,14,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step23721 : Forces 16 158 17 [1,3,9,0,0,6,11,0,8,15,10,14,16,5,2] [] Required := by
  refine collision 8 10 12 15 23 ?_
  decide +kernel

theorem step21839 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,15,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step23717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23718⟩, step23719⟩, True.intro⟩, True.intro⟩, step23720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21840 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,0,10,14,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step19901 : Forces 16 158 15 [1,3,9,0,0,6,11,0,8,0,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step21835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21836⟩, step21837⟩, True.intro⟩, True.intro⟩, step21838⟩, True.intro⟩, step21839⟩, True.intro⟩, True.intro⟩, step21840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19902 : Forces 16 158 15 [1,3,9,0,0,6,11,0,8,0,10,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step17335 : Forces 16 158 14 [1,3,9,0,0,6,11,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step19896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19897⟩, step19898⟩, True.intro⟩, True.intro⟩, step19899⟩, True.intro⟩, step19900⟩, True.intro⟩, step19901⟩, step19902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12156 : Forces 16 158 13 [1,3,9,0,0,6,11,0,8,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17335
  decide +kernel

theorem step6711 : Forces 16 158 12 [1,3,9,0,0,6,11,0,8,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12156
  decide +kernel

theorem step6712 : Forces 16 158 12 [1,3,9,0,0,6,0,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ec599314916a41524e62268c41852082902),(834,p 0x7d9318b2e52924473986922106)] ?_
  decide +kernel

theorem step6713 : Forces 16 158 12 [1,3,9,0,0,6,0,0,8,11,10,0,0,5,2] [] Required := by
  refine priced 99 [(1,p 0x3ef9ec58f6287b126572ce62678e41862083102),(5,p 0x3ef9ec58f62863125d728e62678c41862083102),(3,p 0xfb663164d11ce61a48841842082102),(1,p 0x3ec98c5934473986922106),(3,p 0x3ec98c5933c73986922106),(1,p 0x39ce)] ?_
  decide +kernel

theorem step6714 : Forces 16 158 12 [1,3,9,0,0,6,0,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 10005 [(251,p 0x3e7b583dab3e6a9265728e62678c41862083102),(364,p 0x3e7b583dab3662925d524e62278c41862083102),(335,p 0x3e7b583dab32629255324e61e68841842082102),(84,p 0x6b5a44739c294a),(419,p 0x2239ce),(251,p 0x39ce)] ?_
  decide +kernel

theorem step6715 : Forces 16 158 12 [1,3,9,0,0,6,0,0,8,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5111ce7162108)] ?_
  decide +kernel

theorem step3000 : Forces 16 158 11 [1,3,9,0,0,6,0,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step6708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6709⟩, step6710⟩, True.intro⟩, step6711⟩, step6712⟩, True.intro⟩, step6713⟩, True.intro⟩, step6714⟩, step6715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6716 : Forces 16 158 12 [1,3,9,0,0,6,0,0,8,0,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0fbe62925d728e62678c41862083102),(4,p 0x7cf6b0fb662925d524e62278c41852082902),(4,p 0x7cf6b0cae5a9255320e61e58841842082102),(2,p 0xf6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step6717 : Forces 16 158 12 [1,3,9,11,0,6,0,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10004 [(385,p 0x3e7b587db31492ea9473111ca40e51862883142),(1538,p 0x7cd6b0cae52924d11ce61a2948),(769,p 0xa52839ce)] ?_
  decide +kernel

theorem step6718 : Forces 16 158 12 [1,3,9,0,11,6,0,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(316,p 0x3e7b587df354932a94730939478c41862083102),(105,p 0x3e7b587db31492ea94730939478c41862083102),(211,p 0x3e7b587d931492ea94730939478c41862083102),(105,p 0x3e7b587d931492ea92730939468c41862083102),(263,p 0x1f35ac32a94a4933c73982108),(263,p 0x3dad2ea94a4913c73982108),(158,p 0x1ad68b5ac89e39cc)] ?_
  decide +kernel

theorem step19903 : Forces 16 158 15 [1,3,9,0,0,6,11,0,8,0,0,10,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3e7b587df31492e5a0e29062678c41862083102),(4,p 0x3e7b587db31492e520e25062278c41852082902),(4,p 0x3e7b586572d492a4a0e21061e58841842082102),(2,p 0x3dad2e52942108162108)] ?_
  decide +kernel

theorem step19904 : Forces 16 158 15 [1,3,9,14,0,6,11,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(1111,p 0x1f3dac36c98a495250712830f18a40a51852882942),(556,p 0x7cd6b0cae52924c841c314a),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step19905 : Forces 16 158 15 [1,3,9,0,14,6,11,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1f3dac3ed98a497290712830841478c41862083102),(323,p 0xf9ed6195cb524a92838841858841842082102),(1613,p 0x6b5a5ca5284210)] ?_
  decide +kernel

theorem step19906 : Forces 16 158 15 [1,3,9,0,0,6,11,14,8,0,0,10,0,5,2] [] Required := by
  refine priced 10006 [(299,p 0xf9ed61f64c5245a9029472278c41862083102),(1044,p 0x7cf6b0cae5a9229481e58841842082102),(150,p 0x3e7b586572d491e58841842082102),(149,p 0x6b5a5d52949162108),(1194,p 0x5ca528294a)] ?_
  decide +kernel

theorem step21841 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,14,0,10,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e29062678c41862083102),(4,p 0x1f3dac3e6ad431692e520e25062278c41852082902),(4,p 0x1f3dac325ad42d692a4a0e21061e58841842082102),(2,p 0xf6b45ad62108162108)] ?_
  decide +kernel

theorem step21842 : Forces 16 158 16 [1,3,9,15,0,6,11,0,8,14,0,10,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ed61f316a18b495290712830f1ca40c51862883142),(833,p 0x1f3dac325ad42d692a4a0e21061e2948)] ?_
  decide +kernel

theorem step21843 : Forces 16 158 16 [1,3,9,0,15,6,11,0,8,14,0,10,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0xf9ed61f356a18b497290714830941478c41862083102),(1333,p 0x39ad16b5884202108),(667,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step21844 : Forces 16 158 16 [1,3,9,0,0,6,11,15,8,14,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f3dac3262d42d691e68841842082102),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step23722 : Forces 16 158 17 [1,3,9,0,0,6,11,0,8,14,15,10,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e29062678c41862083102),(4,p 0x7cf6b07b5635aa2e520e25062278c41852082902),(4,p 0x1f3dac2a4a0e21061e58841842082102),(2,p 0x7b5a2108162108)] ?_
  decide +kernel

theorem step23723 : Forces 16 158 17 [1,3,9,16,0,6,11,0,8,14,15,10,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step23724 : Forces 16 158 17 [1,3,9,0,16,6,11,0,8,14,15,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step23725 : Forces 16 158 17 [1,3,9,0,0,6,11,16,8,14,15,10,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x3e7b583dab2678c41862083102),(4,p 0x1f3dac1e58841842082102)] ?_
  decide +kernel

theorem step23726 : Forces 16 158 17 [1,3,9,0,0,6,11,0,8,14,15,10,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102),(1,p 0x294a)] ?_
  decide +kernel

theorem step21845 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,14,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step23722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23723⟩, step23724⟩, True.intro⟩, True.intro⟩, step23725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21846 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,14,0,10,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step19907 : Forces 16 158 15 [1,3,9,0,0,6,11,0,8,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step21841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21842⟩, step21843⟩, True.intro⟩, True.intro⟩, step21844⟩, True.intro⟩, True.intro⟩, step21845⟩, True.intro⟩, step21846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21847 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,0,14,10,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed59f31492e5a0e29062678c41862083102),(4,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(4,p 0xf9ed6172d492a4a0e21061e58841842082102),(2,p 0xf6b452942108162108)] ?_
  decide +kernel

theorem step21848 : Forces 16 158 16 [1,3,9,15,0,6,11,0,8,0,14,10,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step21849 : Forces 16 158 16 [1,3,9,0,15,6,11,0,8,0,14,10,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xf9ed60f6acd98a497290712830841478c41862083102),(2308,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step21850 : Forces 16 158 16 [1,3,9,0,0,6,11,15,8,0,14,10,0,5,2] [] Required := by
  refine priced 9996 [(169,p 0xf9ed60f6acd98a48b5205a8e29462678c41862083102),(339,p 0xf9ed60f6acd98a48b520528e29462678c41862083102),(678,p 0x3e7b5835ab325a9229481e58841842082102),(170,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step23727 : Forces 16 158 17 [1,3,9,0,0,6,11,0,8,15,14,10,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e29062678c41862083102),(4,p 0x7cf6b07b5635aa2e520e25062278c41852082902),(4,p 0x1f3dac2a4a0e21061e58841842082102),(2,p 0x7b5a2108162108)] ?_
  decide +kernel

theorem step23728 : Forces 16 158 17 [1,3,9,16,0,6,11,0,8,15,14,10,0,5,2] [] Required := by
  refine collision 0 4 9 11 29 ?_
  decide +kernel

theorem step23729 : Forces 16 158 17 [1,3,9,0,16,6,11,0,8,15,14,10,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1f3dac1ed597290712830841478c41862083102),(2308,p 0xd6b44210),(769,p 0x6b5a)] ?_
  decide +kernel

theorem step23730 : Forces 16 158 17 [1,3,9,0,0,6,11,16,8,15,14,10,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step23731 : Forces 16 158 17 [1,3,9,0,0,6,11,0,8,15,14,10,16,5,2] [] Required := by
  refine collision 8 10 12 15 23 ?_
  decide +kernel

theorem step21851 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,15,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step23727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23728⟩, step23729⟩, True.intro⟩, True.intro⟩, step23730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21852 : Forces 16 158 16 [1,3,9,0,0,6,11,0,8,0,14,10,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step19908 : Forces 16 158 15 [1,3,9,0,0,6,11,0,8,0,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step21847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21848⟩, step21849⟩, True.intro⟩, True.intro⟩, step21850⟩, True.intro⟩, step21851⟩, True.intro⟩, True.intro⟩, step21852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19909 : Forces 16 158 15 [1,3,9,0,0,6,11,0,8,0,0,10,14,5,2] [] Required := by
  refine priced 10006 [(299,p 0x7d931492e520e25062278c41862083102),(1044,p 0x6572d492a4a0e21061e58841842082102),(150,p 0x32b96a49325071e58841842082102),(149,p 0xbaa52922108162108),(1194,p 0x5ca528294a)] ?_
  decide +kernel

theorem step17336 : Forces 16 158 14 [1,3,9,0,0,6,11,0,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19904⟩, step19905⟩, True.intro⟩, True.intro⟩, step19906⟩, True.intro⟩, step19907⟩, step19908⟩, True.intro⟩, step19909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12157 : Forces 16 158 13 [1,3,9,0,0,6,11,0,8,0,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17336
  decide +kernel

theorem step6719 : Forces 16 158 12 [1,3,9,0,0,6,11,0,8,0,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12157
  decide +kernel

theorem step6720 : Forces 16 158 12 [1,3,9,0,0,6,0,11,8,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(353,p 0x3e7b587dd314918a41528e62678c41862083102),(294,p 0x3e7b587d9314916a41524e62268c41852082902),(177,p 0x3e7b586d92d4914a41320e61e58841842082102),(294,p 0x3e7b586572d4914a41320e61e58841842082102),(58,p 0x1f35ac32a94a4911ce61a2108),(59,p 0x1f35ac32a94a48f1ce61a2108)] ?_
  decide +kernel

theorem step6721 : Forces 16 158 12 [1,3,9,0,0,6,0,0,8,11,0,10,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0x3e7b587cf5a86ad265528e62678c41862083102),(109,p 0x3e7b587ce5a862d25d528e62678c41862083102),(109,p 0x3e7b587ce5a862d25d528e62278c41862083102),(108,p 0x3e7b587cd5a862d25d528e62278c41862083102),(544,p 0x3e7b5864c5a85ad255320e61e58841842082102),(217,p 0xe6b45ad644f1ce61a2108)] ?_
  decide +kernel

theorem step6722 : Forces 16 158 12 [1,3,9,0,0,6,0,0,8,0,11,10,0,5,2] [] Required := by
  refine priced 10005 [(251,p 0x3e7b583dab3e6a9265728e62678c41862083102),(364,p 0x3e7b583dab3662925d524e62278c41862083102),(335,p 0x3e7b583dab32629255324e61e68841842082102),(84,p 0x6b5a44739c294a),(419,p 0x2239ce),(251,p 0x39ce)] ?_
  decide +kernel

theorem step6723 : Forces 16 158 12 [1,3,9,0,0,6,0,0,8,0,0,10,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0xfbe6a9265728e62688e41872083902),(28,p 0xfbe629265728e62678e41872083902),(15,p 0xfbe62925d728e62678e41872083902),(36,p 0xfbe62925d728e62678c41862083102),(12,p 0xfbe62925d728e62278c41862083102),(43,p 0xfb662925d728e62278c41862083102),(130,p 0xfb662925d524e62278c41862083102),(24,p 0xfb662925d524e62268c41862083102),(131,p 0xfb662925d524e62268c41852082902),(185,p 0xdb25a9255320e61e58a41852082902),(154,p 0xcb25a9255320e61e58841842082102),(131,p 0xcae5a9255320e61e58841842082102),(370,p 0xcae52924d11ce61a48841842082102),(1103,p 0x2e529444739c294a)] ?_
  decide +kernel

theorem step3001 : Forces 16 158 11 [1,3,9,0,0,6,0,0,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step6716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6717⟩, step6718⟩, True.intro⟩, step6719⟩, step6720⟩, True.intro⟩, step6721⟩, step6722⟩, True.intro⟩, step6723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3002 : Forces 16 158 11 [1,3,9,0,0,6,0,0,8,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5111ce7162108)] ?_
  decide +kernel

theorem step1310 : Forces 16 158 10 [1,3,9,0,0,6,0,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step2994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step2995⟩, step2996⟩, True.intro⟩, step2997⟩, step2998⟩, True.intro⟩, step2999⟩, step3000⟩, step3001⟩, step3002⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
