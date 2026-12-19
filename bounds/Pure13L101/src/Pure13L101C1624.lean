import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42635 : Forces 13 101 9 [1,0,0,0,6,4,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step230110 : Forces 13 101 12 [1,8,0,0,6,4,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step324053 : Forces 13 101 13 [1,8,11,0,6,4,0,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step324054 : Forces 13 101 13 [1,8,11,12,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step324055 : Forces 13 101 13 [1,8,11,0,6,4,12,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step324056 : Forces 13 101 13 [1,8,11,0,6,4,0,7,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step391000 : Forces 13 101 14 [1,8,11,0,6,4,0,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step391001 : Forces 13 101 14 [1,8,11,13,6,4,0,7,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391002 : Forces 13 101 14 [1,8,11,0,6,4,13,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step391003 : Forces 13 101 14 [1,8,11,0,6,4,0,7,13,12,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step324057 : Forces 13 101 13 [1,8,11,0,6,4,0,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step391000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391001⟩, True.intro⟩, True.intro⟩, step391002⟩, True.intro⟩, step391003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230111 : Forces 13 101 12 [1,8,11,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step324053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324054⟩, True.intro⟩, True.intro⟩, step324055⟩, True.intro⟩, step324056⟩, step324057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324058 : Forces 13 101 13 [1,8,0,11,6,4,0,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step324059 : Forces 13 101 13 [1,8,12,11,6,4,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step391004 : Forces 13 101 14 [1,8,0,11,6,4,12,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step391005 : Forces 13 101 14 [1,8,13,11,6,4,12,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step426436 : Forces 13 101 15 [1,8,0,11,6,4,12,7,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426437 : Forces 13 101 15 [1,8,14,11,6,4,12,7,13,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step426438 : Forces 13 101 15 [1,8,0,11,6,4,12,7,13,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391006 : Forces 13 101 14 [1,8,0,11,6,4,12,7,13,0,3,2] [] Required := by
  refine splitGap ?_ step426436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391007 : Forces 13 101 14 [1,8,0,11,6,4,12,7,0,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step324060 : Forces 13 101 13 [1,8,0,11,6,4,12,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step391004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391006⟩, step391007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391008 : Forces 13 101 14 [1,8,0,11,6,4,0,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step391009 : Forces 13 101 14 [1,8,13,11,6,4,0,7,12,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step391010 : Forces 13 101 14 [1,8,0,11,6,4,13,7,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step426439 : Forces 13 101 15 [1,8,0,11,6,4,0,7,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426440 : Forces 13 101 15 [1,8,14,11,6,4,0,7,12,13,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step426441 : Forces 13 101 15 [1,8,0,11,6,4,14,7,12,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step391011 : Forces 13 101 14 [1,8,0,11,6,4,0,7,12,13,3,2] [] Required := by
  refine splitGap ?_ step426439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324061 : Forces 13 101 13 [1,8,0,11,6,4,0,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step391008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391010⟩, True.intro⟩, True.intro⟩, step391011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324062 : Forces 13 101 13 [1,8,0,11,6,4,0,7,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230112 : Forces 13 101 12 [1,8,0,11,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step324058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324060⟩, True.intro⟩, step324061⟩, step324062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324063 : Forces 13 101 13 [1,8,0,0,6,4,11,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step324064 : Forces 13 101 13 [1,8,12,0,6,4,11,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step324065 : Forces 13 101 13 [1,8,0,12,6,4,11,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step391012 : Forces 13 101 14 [1,8,0,0,6,4,11,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391013 : Forces 13 101 14 [1,8,13,0,6,4,11,7,12,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step391014 : Forces 13 101 14 [1,8,0,13,6,4,11,7,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step391015 : Forces 13 101 14 [1,8,0,0,6,4,11,7,12,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324066 : Forces 13 101 13 [1,8,0,0,6,4,11,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step391012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391013⟩, step391014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324067 : Forces 13 101 13 [1,8,0,0,6,4,11,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230113 : Forces 13 101 12 [1,8,0,0,6,4,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step324063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324064⟩, step324065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324066⟩, step324067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324068 : Forces 13 101 13 [1,8,0,0,6,4,0,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step391016 : Forces 13 101 14 [1,8,12,0,6,4,0,7,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426442 : Forces 13 101 15 [1,8,12,13,6,4,0,7,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426443 : Forces 13 101 15 [1,8,12,13,6,4,14,7,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step426444 : Forces 13 101 15 [1,8,12,13,6,4,0,7,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391017 : Forces 13 101 14 [1,8,12,13,6,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step426442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426443⟩, True.intro⟩, True.intro⟩, step426444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391018 : Forces 13 101 14 [1,8,12,0,6,4,13,7,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step391019 : Forces 13 101 14 [1,8,12,0,6,4,0,7,11,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324069 : Forces 13 101 13 [1,8,12,0,6,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step391016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391017⟩, True.intro⟩, True.intro⟩, step391018⟩, True.intro⟩, True.intro⟩, step391019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324070 : Forces 13 101 13 [1,8,0,12,6,4,0,7,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step391020 : Forces 13 101 14 [1,8,0,0,6,4,12,7,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391021 : Forces 13 101 14 [1,8,13,0,6,4,12,7,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step391022 : Forces 13 101 14 [1,8,0,13,6,4,12,7,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step391023 : Forces 13 101 14 [1,8,0,0,6,4,12,7,11,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324071 : Forces 13 101 13 [1,8,0,0,6,4,12,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step391020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391021⟩, step391022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391024 : Forces 13 101 14 [1,8,0,0,6,4,0,7,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step426445 : Forces 13 101 15 [1,8,13,0,6,4,0,7,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step426446 : Forces 13 101 15 [1,8,13,14,6,4,0,7,11,12,3,2] [] Required := by
  refine collision 1 4 7 12 35 ?_
  decide +kernel

theorem step426447 : Forces 13 101 15 [1,8,13,0,6,4,14,7,11,12,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step391025 : Forces 13 101 14 [1,8,13,0,6,4,0,7,11,12,3,2] [] Required := by
  refine splitGap ?_ step426445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426446⟩, True.intro⟩, True.intro⟩, step426447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391026 : Forces 13 101 14 [1,8,0,13,6,4,0,7,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step391027 : Forces 13 101 14 [1,8,0,0,6,4,13,7,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step324072 : Forces 13 101 13 [1,8,0,0,6,4,0,7,11,12,3,2] [] Required := by
  refine splitGap ?_ step391024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391025⟩, step391026⟩, True.intro⟩, True.intro⟩, step391027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230114 : Forces 13 101 12 [1,8,0,0,6,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step324068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324069⟩, step324070⟩, True.intro⟩, True.intro⟩, step324071⟩, True.intro⟩, True.intro⟩, step324072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324073 : Forces 13 101 13 [1,8,0,0,6,4,0,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step391028 : Forces 13 101 14 [1,8,12,0,6,4,0,7,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442317 : Forces 13 101 16 [1,8,12,13,6,4,0,7,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442318 : Forces 13 101 16 [1,8,12,13,6,4,15,7,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step442319 : Forces 13 101 16 [1,8,12,13,6,4,0,7,15,11,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step426448 : Forces 13 101 15 [1,8,12,13,6,4,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step442317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442318⟩, True.intro⟩, step442319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391029 : Forces 13 101 14 [1,8,12,13,6,4,0,7,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426448
  decide +kernel

theorem step391030 : Forces 13 101 14 [1,8,12,0,6,4,13,7,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step391031 : Forces 13 101 14 [1,8,12,0,6,4,0,7,13,11,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step324074 : Forces 13 101 13 [1,8,12,0,6,4,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step391028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391029⟩, True.intro⟩, True.intro⟩, step391030⟩, True.intro⟩, step391031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391032 : Forces 13 101 14 [1,8,0,12,6,4,0,7,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step391033 : Forces 13 101 14 [1,8,13,12,6,4,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step391034 : Forces 13 101 14 [1,8,0,12,6,4,13,7,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step442320 : Forces 13 101 16 [1,8,0,12,6,4,0,7,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step442321 : Forces 13 101 16 [1,8,15,12,6,4,0,7,13,11,3,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step442322 : Forces 13 101 16 [1,8,0,12,6,4,15,7,13,11,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step426449 : Forces 13 101 15 [1,8,0,12,6,4,0,7,13,11,3,2] [] Required := by
  refine splitGap ?_ step442320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391035 : Forces 13 101 14 [1,8,0,12,6,4,0,7,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426449
  decide +kernel

theorem step324075 : Forces 13 101 13 [1,8,0,12,6,4,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step391032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391034⟩, True.intro⟩, step391035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324076 : Forces 13 101 13 [1,8,0,0,6,4,12,7,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step391036 : Forces 13 101 14 [1,8,0,0,6,4,0,7,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step442323 : Forces 13 101 16 [1,8,13,0,6,4,0,7,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step442324 : Forces 13 101 16 [1,8,13,15,6,4,0,7,12,11,3,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step442325 : Forces 13 101 16 [1,8,13,0,6,4,15,7,12,11,3,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step426450 : Forces 13 101 15 [1,8,13,0,6,4,0,7,12,11,3,2] [] Required := by
  refine splitGap ?_ step442323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442324⟩, True.intro⟩, True.intro⟩, step442325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391037 : Forces 13 101 14 [1,8,13,0,6,4,0,7,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426450
  decide +kernel

theorem step391038 : Forces 13 101 14 [1,8,0,13,6,4,0,7,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step391039 : Forces 13 101 14 [1,8,0,0,6,4,13,7,12,11,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step324077 : Forces 13 101 13 [1,8,0,0,6,4,0,7,12,11,3,2] [] Required := by
  refine splitGap ?_ step391036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391037⟩, step391038⟩, True.intro⟩, True.intro⟩, step391039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230115 : Forces 13 101 12 [1,8,0,0,6,4,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step324073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324074⟩, step324075⟩, True.intro⟩, True.intro⟩, step324076⟩, True.intro⟩, step324077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150724 : Forces 13 101 11 [1,8,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step230110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230111⟩, step230112⟩, True.intro⟩, True.intro⟩, step230113⟩, True.intro⟩, step230114⟩, step230115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88344 : Forces 13 101 10 [1,8,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150724
  decide +kernel

theorem step42636 : Forces 13 101 9 [1,8,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88344
  decide +kernel

theorem step88345 : Forces 13 101 10 [1,0,8,0,6,4,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step88346 : Forces 13 101 10 [1,9,8,0,6,4,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step88347 : Forces 13 101 10 [1,0,8,9,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88348 : Forces 13 101 10 [1,0,8,0,6,4,9,7,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step230116 : Forces 13 101 12 [1,0,8,0,6,4,0,7,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step391040 : Forces 13 101 14 [1,11,8,0,6,4,0,7,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step391041 : Forces 13 101 14 [1,11,8,13,6,4,0,7,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391042 : Forces 13 101 14 [1,11,8,0,6,4,13,7,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step391043 : Forces 13 101 14 [1,11,8,0,6,4,0,7,9,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step324078 : Forces 13 101 13 [1,11,8,0,6,4,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step391040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391041⟩, True.intro⟩, True.intro⟩, step391042⟩, True.intro⟩, True.intro⟩, step391043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230117 : Forces 13 101 12 [1,11,8,0,6,4,0,7,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step324078
  decide +kernel

theorem step230118 : Forces 13 101 12 [1,0,8,11,6,4,0,7,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step230119 : Forces 13 101 12 [1,0,8,0,6,4,11,7,9,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x19314918a40f1883162882),(953,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step230120 : Forces 13 101 12 [1,0,8,0,6,4,0,7,9,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150725 : Forces 13 101 11 [1,0,8,0,6,4,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step230116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230117⟩, True.intro⟩, step230118⟩, True.intro⟩, True.intro⟩, step230119⟩, True.intro⟩, True.intro⟩, step230120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88349 : Forces 13 101 10 [1,0,8,0,6,4,0,7,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150725
  decide +kernel

theorem step230121 : Forces 13 101 12 [1,0,8,0,6,4,0,7,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step230122 : Forces 13 101 12 [1,11,8,0,6,4,0,7,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step230123 : Forces 13 101 12 [1,0,8,11,6,4,0,7,0,9,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step230124 : Forces 13 101 12 [1,0,8,0,6,4,11,7,0,9,3,2] [] Required := by
  refine priced 40 [(4,p 0xc94940d14830e1882),(1,p 0xa92940d14830e1882),(4,p 0xa92940b10830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step230125 : Forces 13 101 12 [1,0,8,0,6,4,0,7,11,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step150726 : Forces 13 101 11 [1,0,8,0,6,4,0,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step230121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230122⟩, True.intro⟩, step230123⟩, True.intro⟩, True.intro⟩, step230124⟩, True.intro⟩, step230125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88350 : Forces 13 101 10 [1,0,8,0,6,4,0,7,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step150726
  decide +kernel

theorem step42637 : Forces 13 101 9 [1,0,8,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88346⟩, True.intro⟩, step88347⟩, True.intro⟩, True.intro⟩, step88348⟩, True.intro⟩, step88349⟩, step88350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42638 : Forces 13 101 9 [1,0,0,8,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(238,p 0x32c98941324e610728839069a3082),(714,p 0x32c98941324e61072883906962882),(477,p 0x324a521ce70a1082)] ?_
  decide +kernel

theorem step42639 : Forces 13 101 9 [1,0,0,0,6,4,8,7,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step88351 : Forces 13 101 10 [1,0,0,0,6,4,0,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step88352 : Forces 13 101 10 [1,9,0,0,6,4,0,7,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step88353 : Forces 13 101 10 [1,0,9,0,6,4,0,7,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step88354 : Forces 13 101 10 [1,0,0,9,6,4,0,7,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step88355 : Forces 13 101 10 [1,0,0,0,6,4,9,7,8,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step88356 : Forces 13 101 10 [1,0,0,0,6,4,0,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step42640 : Forces 13 101 9 [1,0,0,0,6,4,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step88351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88352⟩, step88353⟩, step88354⟩, True.intro⟩, True.intro⟩, step88355⟩, True.intro⟩, True.intro⟩, step88356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88357 : Forces 13 101 10 [1,0,0,0,6,4,0,7,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step88358 : Forces 13 101 10 [1,9,0,0,6,4,0,7,0,8,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step324079 : Forces 13 101 13 [1,0,9,0,6,4,0,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step324080 : Forces 13 101 13 [1,12,9,0,6,4,0,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step324081 : Forces 13 101 13 [1,0,9,12,6,4,0,7,0,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step324082 : Forces 13 101 13 [1,0,9,0,6,4,12,7,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94940d14830e1882),(1666,p 0x10840a1082)] ?_
  decide +kernel

theorem step324083 : Forces 13 101 13 [1,0,9,0,6,4,0,7,12,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d14830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step230126 : Forces 13 101 12 [1,0,9,0,6,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step324079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324080⟩, True.intro⟩, step324081⟩, True.intro⟩, True.intro⟩, step324082⟩, True.intro⟩, step324083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150727 : Forces 13 101 11 [1,0,9,0,6,4,0,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step230126
  decide +kernel

theorem step88359 : Forces 13 101 10 [1,0,9,0,6,4,0,7,0,8,3,2] [] Required := by
  refine advance 4 6 ?_ step150727
  decide +kernel

theorem step88360 : Forces 13 101 10 [1,0,0,9,6,4,0,7,0,8,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98941320e61072883906962882),(1,p 0xc98941320e61072873906922082),(2,p 0x12948739c38a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step88361 : Forces 13 101 10 [1,0,0,0,6,4,9,7,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step88362 : Forces 13 101 10 [1,0,0,0,6,4,0,7,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step42641 : Forces 13 101 9 [1,0,0,0,6,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step88357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88358⟩, step88359⟩, step88360⟩, True.intro⟩, True.intro⟩, step88361⟩, True.intro⟩, step88362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19209 : Forces 13 101 8 [1,0,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42636⟩, step42637⟩, step42638⟩, True.intro⟩, True.intro⟩, step42639⟩, True.intro⟩, step42640⟩, step42641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42642 : Forces 13 101 9 [1,0,0,0,6,4,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step230127 : Forces 13 101 12 [1,8,0,0,6,4,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step324084 : Forces 13 101 13 [1,8,11,0,6,4,0,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step391044 : Forces 13 101 14 [1,8,11,12,6,4,0,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step391045 : Forces 13 101 14 [1,8,11,12,6,4,13,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391046 : Forces 13 101 14 [1,8,11,12,6,4,0,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391047 : Forces 13 101 14 [1,8,11,12,6,4,0,0,7,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step324085 : Forces 13 101 13 [1,8,11,12,6,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391045⟩, step391046⟩, True.intro⟩, step391047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391048 : Forces 13 101 14 [1,8,11,0,6,4,12,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391049 : Forces 13 101 14 [1,8,11,13,6,4,12,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391050 : Forces 13 101 14 [1,8,11,0,6,4,12,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391051 : Forces 13 101 14 [1,8,11,0,6,4,12,0,7,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step324086 : Forces 13 101 13 [1,8,11,0,6,4,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391050⟩, True.intro⟩, step391051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324087 : Forces 13 101 13 [1,8,11,0,6,4,0,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step324088 : Forces 13 101 13 [1,8,11,0,6,4,0,0,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step230128 : Forces 13 101 12 [1,8,11,0,6,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step324084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324085⟩, True.intro⟩, True.intro⟩, step324086⟩, step324087⟩, True.intro⟩, step324088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324089 : Forces 13 101 13 [1,8,0,11,6,4,0,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step324090 : Forces 13 101 13 [1,8,12,11,6,4,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step391052 : Forces 13 101 14 [1,8,0,11,6,4,12,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391053 : Forces 13 101 14 [1,8,13,11,6,4,12,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step426451 : Forces 13 101 15 [1,8,0,11,6,4,12,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426452 : Forces 13 101 15 [1,8,14,11,6,4,12,13,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step426453 : Forces 13 101 15 [1,8,0,11,6,4,12,13,7,14,3,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step391054 : Forces 13 101 14 [1,8,0,11,6,4,12,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step426451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391055 : Forces 13 101 14 [1,8,0,11,6,4,12,0,7,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step324091 : Forces 13 101 13 [1,8,0,11,6,4,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391054⟩, True.intro⟩, step391055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391056 : Forces 13 101 14 [1,8,0,11,6,4,0,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step391057 : Forces 13 101 14 [1,8,13,11,6,4,0,12,7,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step391058 : Forces 13 101 14 [1,8,0,11,6,4,13,12,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step426454 : Forces 13 101 15 [1,8,0,11,6,4,0,12,7,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426455 : Forces 13 101 15 [1,8,14,11,6,4,0,12,7,13,3,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step426456 : Forces 13 101 15 [1,8,0,11,6,4,14,12,7,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step391059 : Forces 13 101 14 [1,8,0,11,6,4,0,12,7,13,3,2] [] Required := by
  refine splitGap ?_ step426454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324092 : Forces 13 101 13 [1,8,0,11,6,4,0,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step391056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391058⟩, True.intro⟩, True.intro⟩, step391059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324093 : Forces 13 101 13 [1,8,0,11,6,4,0,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230129 : Forces 13 101 12 [1,8,0,11,6,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step324089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324091⟩, step324092⟩, True.intro⟩, step324093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324094 : Forces 13 101 13 [1,8,0,0,6,4,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step324095 : Forces 13 101 13 [1,8,12,0,6,4,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step391060 : Forces 13 101 14 [1,8,0,12,6,4,11,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391061 : Forces 13 101 14 [1,8,13,12,6,4,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step426457 : Forces 13 101 15 [1,8,0,12,6,4,11,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426458 : Forces 13 101 15 [1,8,14,12,6,4,11,13,7,0,3,2] [] Required := by
  refine collision 0 4 5 9 35 ?_
  decide +kernel

theorem step426459 : Forces 13 101 15 [1,8,0,12,6,4,11,13,7,14,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step391062 : Forces 13 101 14 [1,8,0,12,6,4,11,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step426457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391063 : Forces 13 101 14 [1,8,0,12,6,4,11,0,7,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step324096 : Forces 13 101 13 [1,8,0,12,6,4,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step391060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391062⟩, True.intro⟩, step391063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391064 : Forces 13 101 14 [1,8,0,0,6,4,11,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391065 : Forces 13 101 14 [1,8,13,0,6,4,11,12,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step391066 : Forces 13 101 14 [1,8,0,13,6,4,11,12,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step391067 : Forces 13 101 14 [1,8,0,0,6,4,11,12,7,13,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step324097 : Forces 13 101 13 [1,8,0,0,6,4,11,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step391064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391065⟩, step391066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324098 : Forces 13 101 13 [1,8,0,0,6,4,11,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230130 : Forces 13 101 12 [1,8,0,0,6,4,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step324094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324095⟩, step324096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324097⟩, True.intro⟩, step324098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324099 : Forces 13 101 13 [1,8,0,0,6,4,0,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step391068 : Forces 13 101 14 [1,8,12,0,6,4,0,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426460 : Forces 13 101 15 [1,8,12,13,6,4,0,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426461 : Forces 13 101 15 [1,8,12,13,6,4,14,11,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step426462 : Forces 13 101 15 [1,8,12,13,6,4,0,11,7,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391069 : Forces 13 101 14 [1,8,12,13,6,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step426460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426461⟩, True.intro⟩, True.intro⟩, step426462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426463 : Forces 13 101 15 [1,8,12,0,6,4,13,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426464 : Forces 13 101 15 [1,8,12,14,6,4,13,11,7,0,3,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step426465 : Forces 13 101 15 [1,8,12,0,6,4,13,11,7,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step391070 : Forces 13 101 14 [1,8,12,0,6,4,13,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step426463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391071 : Forces 13 101 14 [1,8,12,0,6,4,0,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324100 : Forces 13 101 13 [1,8,12,0,6,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step391068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391069⟩, True.intro⟩, True.intro⟩, step391070⟩, True.intro⟩, True.intro⟩, step391071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324101 : Forces 13 101 13 [1,8,0,12,6,4,0,11,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step391072 : Forces 13 101 14 [1,8,0,0,6,4,12,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391073 : Forces 13 101 14 [1,8,13,0,6,4,12,11,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step391074 : Forces 13 101 14 [1,8,0,13,6,4,12,11,7,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step391075 : Forces 13 101 14 [1,8,0,0,6,4,12,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324102 : Forces 13 101 13 [1,8,0,0,6,4,12,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step391072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391073⟩, step391074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391076 : Forces 13 101 14 [1,8,0,0,6,4,0,11,7,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step391077 : Forces 13 101 14 [1,8,13,0,6,4,0,11,7,12,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step391078 : Forces 13 101 14 [1,8,0,13,6,4,0,11,7,12,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step391079 : Forces 13 101 14 [1,8,0,0,6,4,13,11,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step324103 : Forces 13 101 13 [1,8,0,0,6,4,0,11,7,12,3,2] [] Required := by
  refine splitGap ?_ step391076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391077⟩, step391078⟩, True.intro⟩, True.intro⟩, step391079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230131 : Forces 13 101 12 [1,8,0,0,6,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step324099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324100⟩, step324101⟩, True.intro⟩, True.intro⟩, step324102⟩, True.intro⟩, True.intro⟩, step324103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230132 : Forces 13 101 12 [1,8,0,0,6,4,0,0,7,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step150728 : Forces 13 101 11 [1,8,0,0,6,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230128⟩, step230129⟩, True.intro⟩, True.intro⟩, step230130⟩, step230131⟩, True.intro⟩, step230132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88363 : Forces 13 101 10 [1,8,0,0,6,4,0,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150728
  decide +kernel

theorem step42643 : Forces 13 101 9 [1,8,0,0,6,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88363
  decide +kernel

theorem step88364 : Forces 13 101 10 [1,0,8,0,6,4,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step88365 : Forces 13 101 10 [1,9,8,0,6,4,0,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step88366 : Forces 13 101 10 [1,0,8,9,6,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step230133 : Forces 13 101 12 [1,0,8,0,6,4,9,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step230134 : Forces 13 101 12 [1,11,8,0,6,4,9,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step230135 : Forces 13 101 12 [1,0,8,11,6,4,9,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step230136 : Forces 13 101 12 [1,0,8,0,6,4,9,11,7,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x19314918a40f1883162882),(953,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step230137 : Forces 13 101 12 [1,0,8,0,6,4,9,0,7,11,3,2] [] Required := by
  refine priced 10000 [(144,p 0x32620e310616829320831e3882),(625,p 0x13210710830f18830e1882),(1443,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step150729 : Forces 13 101 11 [1,0,8,0,6,4,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230134⟩, True.intro⟩, step230135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230136⟩, True.intro⟩, step230137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88367 : Forces 13 101 10 [1,0,8,0,6,4,9,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150729
  decide +kernel

theorem step230138 : Forces 13 101 12 [1,0,8,0,6,4,0,9,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step391080 : Forces 13 101 14 [1,11,8,0,6,4,0,9,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step391081 : Forces 13 101 14 [1,11,8,13,6,4,0,9,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391082 : Forces 13 101 14 [1,11,8,0,6,4,13,9,7,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c52078c41852082902),(741,p 0xc98a48c52068c41842082102)] ?_
  decide +kernel

theorem step391083 : Forces 13 101 14 [1,11,8,0,6,4,0,9,7,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step324104 : Forces 13 101 13 [1,11,8,0,6,4,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step391080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391081⟩, True.intro⟩, True.intro⟩, step391082⟩, True.intro⟩, True.intro⟩, step391083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230139 : Forces 13 101 12 [1,11,8,0,6,4,0,9,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step324104
  decide +kernel

theorem step230140 : Forces 13 101 12 [1,0,8,11,6,4,0,9,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step230141 : Forces 13 101 12 [1,0,8,0,6,4,11,9,7,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x19314918a40f1883162882),(953,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step230142 : Forces 13 101 12 [1,0,8,0,6,4,0,9,7,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150730 : Forces 13 101 11 [1,0,8,0,6,4,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step230138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230139⟩, True.intro⟩, step230140⟩, True.intro⟩, True.intro⟩, step230141⟩, True.intro⟩, True.intro⟩, step230142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88368 : Forces 13 101 10 [1,0,8,0,6,4,0,9,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150730
  decide +kernel

theorem step88369 : Forces 13 101 10 [1,0,8,0,6,4,0,0,7,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step42644 : Forces 13 101 9 [1,0,8,0,6,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88365⟩, True.intro⟩, step88366⟩, True.intro⟩, True.intro⟩, step88367⟩, step88368⟩, True.intro⟩, step88369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88370 : Forces 13 101 10 [1,0,0,8,6,4,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step88371 : Forces 13 101 10 [1,9,0,8,6,4,0,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step88372 : Forces 13 101 10 [1,0,9,8,6,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step88373 : Forces 13 101 10 [1,0,0,8,6,4,9,0,7,0,3,2] [] Required := by
  refine priced 10002 [(153,p 0x19314932620e250612828841079a3082),(204,p 0x19314932520e250612828841079a3082),(153,p 0x19314932520e25061282884106962882),(766,p 0x3262924c941c58e1882)] ?_
  decide +kernel

theorem step88374 : Forces 13 101 10 [1,0,0,8,6,4,0,9,7,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step88375 : Forces 13 101 10 [1,0,0,8,6,4,0,0,7,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step42645 : Forces 13 101 9 [1,0,0,8,6,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88371⟩, step88372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88373⟩, step88374⟩, True.intro⟩, step88375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88376 : Forces 13 101 10 [1,0,0,0,6,4,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step88377 : Forces 13 101 10 [1,9,0,0,6,4,8,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step230143 : Forces 13 101 12 [1,0,9,0,6,4,8,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step230144 : Forces 13 101 12 [1,11,9,0,6,4,8,0,7,0,3,2] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step230145 : Forces 13 101 12 [1,0,9,11,6,4,8,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step230146 : Forces 13 101 12 [1,0,9,0,6,4,8,11,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step230147 : Forces 13 101 12 [1,0,9,0,6,4,8,0,7,11,3,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step150731 : Forces 13 101 11 [1,0,9,0,6,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230144⟩, True.intro⟩, step230145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230146⟩, True.intro⟩, step230147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88378 : Forces 13 101 10 [1,0,9,0,6,4,8,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150731
  decide +kernel

theorem step88379 : Forces 13 101 10 [1,0,0,9,6,4,8,0,7,0,3,2] [] Required := by
  refine priced 10002 [(153,p 0x19314932620e250612828841079a3082),(204,p 0x19314932520e250612828841079a3082),(153,p 0x19314932520e25061282884106962882),(766,p 0x3262924c941c58e1882)] ?_
  decide +kernel

theorem step88380 : Forces 13 101 10 [1,0,0,0,6,4,8,9,7,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step88381 : Forces 13 101 10 [1,0,0,0,6,4,8,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42646 : Forces 13 101 9 [1,0,0,0,6,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88377⟩, step88378⟩, step88379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88380⟩, True.intro⟩, step88381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88382 : Forces 13 101 10 [1,0,0,0,6,4,0,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step88383 : Forces 13 101 10 [1,9,0,0,6,4,0,8,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step88384 : Forces 13 101 10 [1,0,9,0,6,4,0,8,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step88385 : Forces 13 101 10 [1,0,0,9,6,4,0,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step88386 : Forces 13 101 10 [1,0,0,0,6,4,9,8,7,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step88387 : Forces 13 101 10 [1,0,0,0,6,4,0,8,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step42647 : Forces 13 101 9 [1,0,0,0,6,4,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step88382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88383⟩, step88384⟩, step88385⟩, True.intro⟩, True.intro⟩, step88386⟩, True.intro⟩, True.intro⟩, step88387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42648 : Forces 13 101 9 [1,0,0,0,6,4,0,0,7,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x4cf1ce61638a1082)] ?_
  decide +kernel

theorem step19210 : Forces 13 101 8 [1,0,0,0,6,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42643⟩, step42644⟩, step42645⟩, True.intro⟩, True.intro⟩, step42646⟩, step42647⟩, True.intro⟩, step42648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19211 : Forces 13 101 8 [1,0,0,0,6,4,0,0,0,7,3,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

end Pure13L101
